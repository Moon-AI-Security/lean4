/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Tactic.Replace
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Simp.Diagnostics
public import Lean.Meta.Match.Value
public import Lean.Meta.MonadSimp
public import Lean.Util.CollectLooseBVars
import Lean.Meta.HaveTelescope
import Lean.PrettyPrinter
import Lean.ExtraModUses
public section
namespace Lean.Meta
namespace Simp

register_builtin_option backward.dsimp.proofs : Bool := {
    defValue := false
    descr    := "Let `dsimp` simplify proof terms"
  }


register_builtin_option debug.simp.check.have : Bool := {
    defValue := false
    descr    := "(simp) enable consistency checks for `have` telescope simplification"
  }

builtin_initialize congrHypothesisExceptionId : InternalExceptionId ←
  registerInternalExceptionId `congrHypothesisFailed

builtin_initialize dsimpFastBailExceptionId : InternalExceptionId ←
  registerInternalExceptionId `dsimpFastBail

def throwCongrHypothesisFailed : MetaM α :=
  throw <| Exception.internal congrHypothesisExceptionId

/-- Return true if `e` is of the form `ofNat n` where `n` is a kernel Nat literal -/
def isOfNatNatLit (e : Expr) : Bool :=
  e.isAppOf ``OfNat.ofNat && e.getAppNumArgs >= 3 && (e.getArg! 1).isRawNatLit

/--
If `e` is a raw Nat literal and `OfNat.ofNat` is not in the list of declarations to unfold,
return an `OfNat.ofNat`-application.
-/
def foldRawNatLit (e : Expr) : SimpM Expr := do
  match e.rawNatLit? with
  | some n =>
    /- If `OfNat.ofNat` is marked to be unfolded, we do not pack orphan nat literals as `OfNat.ofNat` applications
        to avoid non-termination. See issue #788.  -/
    if (← readThe Simp.Context).isDeclToUnfold ``OfNat.ofNat then
      return e
    else
      return toExpr n
  | none   => return e

/-- Return true if `e` is of the form `ofScientific n b m` where `n` and `m` are kernel Nat literals. -/
def isOfScientificLit (e : Expr) : Bool :=
  e.isAppOfArity ``OfScientific.ofScientific 5 && (e.getArg! 4).isRawNatLit && (e.getArg! 2).isRawNatLit

/-- Return true if `e` is of the form `Char.ofNat n` where `n` is a kernel Nat literals. -/
def isCharLit (e : Expr) : Bool :=
  e.isAppOfArity ``Char.ofNat 1 && e.appArg!.isRawNatLit

/--
Unfold definition even if it is not marked as `@[reducible]`.
Remark: We never unfold irreducible definitions. Mathlib relies on that in the implementation of the
command `irreducible_def`.
-/
private def unfoldDefinitionAny? (e : Expr) : MetaM (Option Expr) := do
  if let .const declName _ := e.getAppFn then
    if (← isIrreducible declName) then
      return none
  unfoldDefinition? e (ignoreTransparency := true)

private def reduceProjFn? (e : Expr) : SimpM (Option Expr) := do
  matchConst e.getAppFn (fun _ => pure none) fun cinfo _ => do
    match (← getProjectionFnInfo? cinfo.name) with
    | none => return none
    | some projInfo =>
      /- Helper function for applying `reduceProj?` to the result of `unfoldDefinition?` -/
      let reduceProjCont? (e? : Option Expr) : SimpM (Option Expr) := do
        match e? with
        | none   => pure none
        | some e =>
          match (← withSimpMetaConfig <| reduceProj? e.getAppFn) with
          | some f => return some (mkAppN f e.getAppArgs)
          | none   => return none
      if projInfo.fromClass then
        -- `class` projection
        if (← getContext).isDeclToUnfold cinfo.name then
          /-
          If user requested `class` projection to be unfolded (e.g., `simp [X.x]`), we set transparency
          mode to `.instances` and invoke `unfoldDefinition?`.
          Recall that `unfoldDefinition?` has support for unfolding this kind of projection when
          transparency mode is `.instances`.

          Note: this unfolds the projection function but may leave a `.proj` node that cannot be further
          reduced. For example, given:
          ```
          def a' := 0; def b' := 0
          class X where x : Nat
          instance instX (n : Nat) : X where x := n
          ```
          `simp [X.x]` on `(instX a').x = (instX b').x` unfolds `X.x` to expose `.proj X 0 (instX a')`,
          but cannot reduce further because `instX a'` is not a constructor application at `.reducible`.
          The resulting goal `(instX a').1 = (instX b').1` is expected and reasonable: the user explicitly
          requested the unfolding, and the projection is stuck because `a'` and `b'` are semireducible.
          -/
          let e? ← withReducibleAndInstances <| unfoldDefinition? e
          if e?.isSome then
            recordSimpTheorem (.decl cinfo.name)
          return e?
        else
          /-
          Recall that class projections are **not** marked with `[reducible]` because we want them to be
          in "reducible canonical form". However, if we have a class projection of the form `Class.projFn (Class.mk ...)`,
          we want to reduce it. See issue #1869 for an example where this is important.
          -/
          unless e.getAppNumArgs > projInfo.numParams do
            return none
          let major := e.getArg! projInfo.numParams
          unless (← isConstructorApp major) do
            return none
          if backward.whnf.reducibleClassField.get (← getOptions) then
            /-
            When `backward.whnf.reducibleClassField` is `true`, `unfoldDefault` (in WHNF.lean)
            already reduces the `.proj` node during `unfoldDefinitionAny?`, so `reduceProjCont?`
            would discard the fully-reduced result because it expects a `.proj` head.
            We return the unfolded result directly; the dsimp traversal will revisit it
            (via `.visit`) and handle any remaining `.proj` nodes naturally.
            -/
            unfoldDefinitionAny? e
          else
            reduceProjCont? (← unfoldDefinitionAny? e)
      else
        -- `structure` projections
        reduceProjCont? (← unfoldDefinition? e)

private def reduceFVar (cfg : Config) (thms : SimpTheoremsArray) (e : Expr) : SimpM Expr := do
  let localDecl ← getFVarLocalDecl e
  if cfg.zetaDelta || thms.isLetDeclToUnfold e.fvarId! || localDecl.isImplementationDetail then
    if !cfg.zetaDelta && thms.isLetDeclToUnfold e.fvarId! then
      recordSimpTheorem (.fvar localDecl.fvarId)
    let some v := localDecl.value? | return e
    return v
  else
    return e

/--
  Return true if `declName` is the name of a definition of the form
  ```
  def declName ... :=
    match ... with
    | ...
  ```
-/
private partial def isMatchDef (declName : Name) : CoreM Bool := do
  let .defnInfo info ← getConstInfo declName | return false
  return go (← getEnv) info.value
where
  go (env : Environment) (e : Expr) : Bool :=
    if e.isLambda then
      go env e.bindingBody!
    else
      let f := e.getAppFn
      f.isConst && isMatcherCore env f.constName!

/--
Try to unfold `e`.
-/
private def unfold? (e : Expr) : SimpM (Option Expr) := do
  let f := e.getAppFn
  if !f.isConst then
    return none
  let fName := f.constName!
  let ctx ← getContext
  let rec unfoldDeclToUnfold? : SimpM (Option Expr) := do
    let options ← getOptions
    let cfg ← getConfig
    -- Support for issue #2042
    if cfg.unfoldPartialApp -- If we are unfolding partial applications, ignore issue #2042
       -- When smart unfolding is enabled, and `f` supports it, we don't need to worry about issue #2042
       || (smartUnfolding.get options && (← getEnv).contains (mkSmartUnfoldingNameFor fName)) then
      unfoldDefinitionAny? e
    else
      -- We are not unfolding partial applications, and `fName` does not have smart unfolding support.
      -- Thus, we must check whether the arity of the function >= number of arguments.
      let some cinfo := (← getEnv).find? fName | return none
      let some value := cinfo.value? | return none
      let arity := value.getNumHeadLambdas
      -- Partially applied function, return `none`. See issue #2042
      if arity > e.getAppNumArgs then return none
      unfoldDefinitionAny? e
  if (← isProjectionFn fName) then
    return none -- should be reduced by `reduceProjFn?`
  else if ctx.config.autoUnfold then
    if ctx.simpTheorems.isErased (.decl fName) then
      return none
    else if hasSmartUnfoldingDecl (← getEnv) fName then
      unfoldDefinitionAny? e
    else if (← isMatchDef fName) then
      let some value ← unfoldDefinitionAny? e | return none
      let .reduced value ← withSimpMetaConfig <| reduceMatcher? value | return none
      return some value
    else
      return none
  else if ctx.isDeclToUnfold fName then
    unfoldDeclToUnfold?
  else
    return none

private def reduceStep (e : Expr) : SimpM Expr := do
  let cfg ← getConfig
  let f := e.getAppFn
  if f.isMVar then
    return (← instantiateMVars e)
  withSimpMetaConfig do
  if cfg.beta then
    if f.isHeadBetaTargetFn false then
      return f.betaRev e.getAppRevArgs
  -- TODO: eta reduction
  if cfg.proj then
    match (← reduceProj? e) with
    | some e => return e
    | none =>
    match (← reduceProjFn? e) with
    | some e => return e
    | none   => pure ()
  if cfg.iota then
    match (← reduceRecMatcher? e) with
    | some e => return e
    | none   => pure ()
  if let .letE _ _ v b nondep := e then
    if cfg.zeta && (!nondep || cfg.zetaHave) then
      return expandLet b #[v] (zetaHave := cfg.zetaHave)
    else if cfg.zetaUnused && !b.hasLooseBVars then
      return consumeUnusedLet b
  match (← unfold? e) with
  | some e' =>
    trace[Meta.Tactic.simp.rewrite] "unfold {.ofConst e.getAppFn}, {e} ==> {e'}"
    recordSimpTheorem (.decl e.getAppFn.constName!)
    return e'
  | none => foldRawNatLit e

private partial def reduce (e : Expr) : SimpM Expr := withIncRecDepth do
  let e' ← reduceStep e
  if e' == e then
    return e'
  else
    trace[Debug.Meta.Tactic.simp] "reduce {e} => {e'}"
    reduce e'

instance : Inhabited (SimpM α) where
  default := fun _ _ _ => default

partial def lambdaTelescopeDSimp (e : Expr) (k : Array Expr → Expr → SimpM α) : SimpM α := do
  go #[] e
where
  go (xs : Array Expr) (e : Expr) : SimpM α := do
    match e with
    | .lam n d b c => withLocalDecl n c (← dsimp d) fun x => go (xs.push x) (b.instantiate1 x)
    | e => k xs e

/--
We use `withNewLemmas` whenever updating the local context.
-/
def withNewLemmas {α} (xs : Array Expr) (f : SimpM α) : SimpM α := do
  if (← getConfig).contextual then
    withFreshCache do
      let mut s ← getSimpTheorems
      let mut updated := false
      let ctx ← getContext
      for x in xs do
        if (← isProof x) then
          s ← s.addTheorem (.fvar x.fvarId!) x (config := ctx.indexConfig)
          updated := true
      if updated then
        withSimpTheorems s f
      else
        f
  else if (← getMethods).wellBehavedDischarge then
    -- See comment at `Methods.wellBehavedDischarge` to understand why
    -- we don't have to reset the cache
    f
  else
    withFreshCache do f

instance : MonadSimp SimpM where
  simp e := do
    let r ← simp e
    if r.expr == e then
      return .rfl
    else
      return .step r.expr (← r.getProof)
  dsimp := dsimp
  withNewLemmas := withNewLemmas

def simpProj (e : Expr) : SimpM Result := do
  match (← withSimpMetaConfig <| reduceProj? e) with
  | some e => return { expr := e }
  | none =>
    let s := e.projExpr!
    let r ← simp s
    let eNew := e.updateProj! r.expr
    let some h := r.proof? | return { expr := eNew }
    -- The motive is only needed here. Type checking it visits `e`, and `simpProj` is nested along projection chains.
    let motive? ← withLocalDeclD `s (← inferType s) fun s => do
      let p := e.updateProj! s
      if (← dependsOn (← inferType p) s.fvarId!) then
        return none
      else
        let motive ← mkLambdaFVars #[s] (← mkEq e p)
        if !(← isTypeCorrect motive) then
          return none
        else
          return some motive
    if let some motive := motive? then
      let hNew ← mkEqNDRec motive (← mkEqRefl e) h
      return { expr := eNew, proof? := some hNew }
    else
      return { expr := (← dsimp e) }

def simpConst (e : Expr) : SimpM Result :=
  return { expr := (← reduce e) }

def simpLambda (e : Expr) : SimpM Result :=
  withParent e <| lambdaTelescopeDSimp e fun xs e => withNewLemmas xs do
    let r ← simp e
    r.addLambdas xs

def simpArrow (e : Expr) : SimpM Result := do
  trace[Debug.Meta.Tactic.simp] "arrow {e}"
  let p := e.bindingDomain!
  let q := e.bindingBody!
  let rp ← simp p
  trace[Debug.Meta.Tactic.simp] "arrow [{(← getConfig).contextual}] {p} [{← isProp p}] -> {q} [{← isProp q}]"
  if (← pure (← getConfig).contextual <&&> isProp p <&&> isProp q) then
    trace[Debug.Meta.Tactic.simp] "ctx arrow {rp.expr} -> {q}"
    withLocalDeclD e.bindingName! rp.expr fun h => withNewLemmas #[h] do
      let rq ← simp q
      match rq.proof? with
      | none    => mkImpCongr e rp rq
      | some hq =>
        let hq ← mkLambdaFVars #[h] hq
        /-
          We use the default reducibility setting at `mkImpDepCongrCtx` and `mkImpCongrCtx` because they use the theorems
          ```lean
          @implies_dep_congr_ctx : ∀ {p₁ p₂ q₁ : Prop}, p₁ = p₂ → ∀ {q₂ : p₂ → Prop}, (∀ (h : p₂), q₁ = q₂ h) → (p₁ → q₁) = ∀ (h : p₂), q₂ h
          @implies_congr_ctx : ∀ {p₁ p₂ q₁ q₂ : Prop}, p₁ = p₂ → (p₂ → q₁ = q₂) → (p₁ → q₁) = (p₂ → q₂)
          ```
          And the proofs may be from `rfl` theorems which are now omitted. Moreover, we cannot establish that the two
          terms are definitionally equal using `withReducible`.
          TODO (better solution): provide the problematic implicit arguments explicitly. It is more efficient and avoids this
          problem.
          -/
        if rq.expr.containsFVar h.fvarId! then
          return { expr := (← mkForallFVars #[h] rq.expr), proof? := (← withDefault <| mkImpDepCongrCtx (← rp.getProof) hq) }
        else
          return { expr := e.updateForallE! rp.expr rq.expr, proof? := (← withDefault <| mkImpCongrCtx (← rp.getProof) hq) }
  else
    mkImpCongr e rp (← simp q)

def simpForall (e : Expr) : SimpM Result := withParent e do
  trace[Debug.Meta.Tactic.simp] "forall {e}"
  if e.isArrow then
    simpArrow e
  else if (← isProp e) then
    /- The forall is a proposition. -/
    let domain := e.bindingDomain!
    if (← isProp domain) then
      /-
      The domain of the forall is also a proposition, and we can use `forall_prop_domain_congr`
      IF we can simplify the domain.
      -/
      let rd ← simp domain
      -- A proof of `p₁ = p₁` is dropped. The cast `h₁.substr a` below would otherwise survive inside
      -- proof arguments that `simp` does not visit, so the result would never be equal to the
      -- input and `visitPostContinue` would loop.
      let rd := if rd.expr == domain then { expr := domain } else rd
      if let some h₁ := rd.proof? then
        /- Using
        ```
        theorem forall_prop_domain_congr {p₁ p₂ : Prop} {q₁ : p₁ → Prop} {q₂ : p₂ → Prop}
            (h₁ : p₁ = p₂)
            (h₂ : ∀ a : p₂, q₁ (h₁.substr a) = q₂ a)
            : (∀ a : p₁, q₁ a) = (∀ a : p₂, q₂ a)
        ```
        Remark: we should consider whether we want to add congruence lemma support for arbitrary `forall`-expressions.
        Then, the theorem above can be marked as `@[congr]` and the following code deleted.
        -/
        let p₁ := domain
        let p₂ := rd.expr
        let q₁ := mkLambda e.bindingName! e.bindingInfo! p₁ e.bindingBody!
        let result ← withLocalDecl e.bindingName! e.bindingInfo! p₂ fun a => withNewLemmas #[a] do
          let prop := mkSort Level.zero
          let h₁_substr_a := mkApp6 (mkConst ``Eq.substr [Level.one]) prop (mkLambda `x .default prop (mkBVar 0)) p₂ p₁ h₁ a
          let q_h₁_substr_a := e.bindingBody!.instantiate1 h₁_substr_a
          let rb ← simp q_h₁_substr_a
          let h₂ ← mkLambdaFVars #[a] (← rb.getProof)
          let q₂ ← mkLambdaFVars #[a] rb.expr
          let result ← mkForallFVars #[a] rb.expr
          let proof := mkApp6 (mkConst ``forall_prop_domain_congr) p₁ p₂ q₁ q₂ h₁ h₂
          return { expr := result, proof? := proof }
        return result
    let domain ← dsimp domain
    withLocalDecl e.bindingName! e.bindingInfo! domain fun x => withNewLemmas #[x] do
      let b := e.bindingBody!.instantiate1 x
      let rb ← simp b
      let eNew ← mkForallFVars #[x] rb.expr
      match rb.proof? with
      | none   => return { expr := eNew }
      | some h => return { expr := eNew, proof? := (← mkForallCongr (← mkLambdaFVars #[x] h)) }
  else
    return { expr := (← dsimp e) }

/-- Adapter for `Meta.simpHaveTelescope` -/
def simpHaveTelescope (e : Expr) : SimpM Result := do
  -- **Note**: Eliminating unused-let declarations in a single pass may produce O(n^2) proofs.
  let zetaUnusedMode := if (← getConfig).zetaUnused then .singlePass else .no
  match (← Meta.simpHaveTelescope e zetaUnusedMode) with
  | .rfl => return { expr := e }
  | .step e' h =>
    if debug.simp.check.have.get (← getOptions) then
      check e'
      check h
    return { expr := e', proof? := h }

/--
Routine for simplifying `let` expressions.

If it is a `have`, we use `simpHaveTelescope` to simplify entire telescopes at once, to avoid quadratic behavior
arising from locally nameless expression representations.

We assume that dependent `let`s are dependent,
but if `Config.letToHave` is enabled then we attempt to transform it into a `have`.
If that does not change it, then it is only `dsimp`ed.
-/
def simpLet (e : Expr) : SimpM Result := do
  withTraceNode `Debug.Meta.Tactic.simp (fun _ => return m!"let{indentExpr e}") do
    assert! e.isLet
    /-
    Recall: `simpLet` is called after `reduceStep` is applied, so `simpLet` is not responsible for zeta reduction.
    Hence, the expression is a `let` or `have` that is not reducible in the current configuration.
    -/
    if e.letNondep! then
      simpHaveTelescope e
    else
      /-
      When `cfg.letToHave` is true, we use `letToHave` to decide whether or not this `let` is dependent.
      If it becomes a `have`, then we can jump right into simplifying the `have` telescope.
      -/
      let e ←
        if (← getConfig).letToHave then
          let eNew ← letToHave e
          if eNew.isLet && eNew.letNondep! then
            trace[Debug.Meta.Tactic.simp] "letToHave ==>{indentExpr eNew}"
            return ← simpHaveTelescope eNew
          pure eNew
        else
          pure e
      /-
      The `let` is dependent.
      We fall back to doing only definitional simplification.

      Note that for `let x := v; b`, if we had a rewrite `h : b = b'` given `x := v` in the local context,
      we could abstract `x` to get `(let x := v; h) : (let x := v; b = b')` and then use the fact that
      this type is definitionally equal to `(let x := v; b) = (let x := v; b')`.
      -/
      return { expr := (← dsimp e) }

private def dsimpReduce : DSimproc := fun e => do
  let mut eNew ← reduce e
  if eNew.isFVar then
    eNew ← reduceFVar (← getConfig) (← getSimpTheorems) eNew
  if eNew != e then return .visit eNew else return .done e

/-- Auxiliary `dsimproc` for not visiting proof terms. -/
private def doNotVisitProofs : DSimproc := fun e => do
  if ← isProof e then
    if !backward.dsimp.proofs.get (← getOptions) then
      return .done e
    else
      return .continue e
  else
    return .continue e

/-- Helper `dsimproc` for `doNotVisitOfNat` and `doNotVisitOfScientific` -/
private def doNotVisit (pred : Expr → Bool) (declName : Name) : DSimproc := fun e => do
  if pred e then
    if (← readThe Simp.Context).isDeclToUnfold declName then
      return .continue e
    else
      -- Users may have added a `[simp]` rfl theorem for the literal
      match (← (← getMethods).dpost e) with
      | .continue none => return .done e
      | r => return r
  else
    return .continue e

/--
Auxiliary `dsimproc` for not visiting `OfNat.ofNat` application subterms.
This is the `dsimp` equivalent of the approach used at `visitApp`.
Recall that we fold orphan raw Nat literals.
-/
private def doNotVisitOfNat : DSimproc := doNotVisit isOfNatNatLit ``OfNat.ofNat

/--
Auxiliary `dsimproc` for not visiting `OfScientific.ofScientific` application subterms.
-/
private def doNotVisitOfScientific : DSimproc := doNotVisit isOfScientificLit ``OfScientific.ofScientific

/--
Auxiliary `dsimproc` for not visiting `Char` literal subterms.
-/
private def doNotVisitCharLit : DSimproc := doNotVisit isCharLit ``Char.ofNat

private def trieHasNoDsimpRule (useBackward : Bool) : Nat → DiscrTree.Trie SimpTheorem → Bool
  | 0, _ => false
  | _, .lazy _ => false
  | fuel + 1, .chain _ child => trieHasNoDsimpRule useBackward fuel child
  | _, .suffix _ _ thm => !(thm.rfl || (useBackward && thm.backwardRfl))
  | fuel + 1, .node vs children =>
    vs.all (fun thm => !(thm.rfl || (useBackward && thm.backwardRfl))) &&
    children.all (fun (_, c) => trieHasNoDsimpRule useBackward fuel c)

private def treeHasNoDsimpRule (tree : SimpTheoremTree) (useBackward : Bool) : Bool :=
  if tree.root.isEmpty then
    true
  else
    match tree.root.foldlM (init := (0 : Nat)) (fun cnt _ trie =>
      if cnt >= 16 then
        none
      else if trieHasNoDsimpRule useBackward 32 trie then
        some (cnt + 1)
      else
        none) with
    | some _ => true
    | none => false

private def canUseFastDSimp (ctx : Context) (simprocs : SimprocsArray) (opts : Options) : Bool :=
  let useBackward := backward.defeqAttrib.useBackward.get opts
  ctx.config.dsimp &&
  !ctx.config.singlePass &&
  !debug.tactic.simp.checkDefEqAttr.get opts &&
  simprocs.all (fun s => s.pre.root.isEmpty && s.post.root.isEmpty) &&
  ctx.simpTheorems.all (fun thms =>
    treeHasNoDsimpRule thms.pre useBackward && treeHasNoDsimpRule thms.post useBackward)

private def doNotVisitNoPost (pred : Expr → Bool) (declName : Name) : DSimproc := fun e => do
  if pred e then
    if (← readThe Simp.Context).isDeclToUnfold declName then
      return .continue e
    else
      return .done e
  else
    return .continue e

private def isSyntacticCtorApp (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const declName _ => env.isConstructor declName
  | _ => false

private def typeMayBeClass (env : Environment) : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e with
    | .forallE _ _ b _ => typeMayBeClass env fuel b
    | .mdata _ b => typeMayBeClass env fuel b
    | .sort _ | .lit _ => false
    | .const declName _ =>
      if isClass env declName then
        true
      else
        match env.find? declName with
        | some (.inductInfo _) => false
        | some (.defnInfo val) => typeMayBeClass env fuel val.value
        | some (.axiomInfo _) | some (.opaqueInfo _) => false
        | _ => true
    | .app .. =>
      match e.getAppFn with
      | .const declName _ =>
        if isClass env declName then
          true
        else
          match env.find? declName with
          | some (.inductInfo _) => false
          | some (.defnInfo val) => typeMayBeClass env fuel val.value
          | some (.axiomInfo _) | some (.opaqueInfo _) => false
          | _ => true
      | _ => true
    | _ => true

private def mayReturnSort (env : Environment) : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e with
    | .sort _ => true
    | .forallE _ _ b _ => mayReturnSort env fuel b
    | .mdata _ b => mayReturnSort env fuel b
    | .const declName _ =>
      match env.find? declName with
      | some (.defnInfo val) => mayReturnSort env fuel val.value
      | some (.inductInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) => false
      | _ => true
    | .app .. =>
      match e.getAppFn with
      | .const declName _ =>
        match env.find? declName with
        | some (.defnInfo val) => mayReturnSort env fuel val.value
        | some (.inductInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) => false
        | _ => true
      | _ => true
    | _ => false

private def isAppliedProp (type : Expr) : Nat → Bool
  | 0 => type.isProp
  | n + 1 =>
    match type with
    | .forallE _ _ b _ => isAppliedProp b n
    | .mdata _ b => isAppliedProp b (n + 1)
    | _ => false

private partial def typeMayHideClassBinder (env : Environment) (dsimpProofs : Bool)
    (indMemo : IO.Ref (Std.HashMap Name Bool)) (e : Expr) : IO Bool :=
  checkType 24 {} none e
where
  checkInduct (fuel : Nat) (visiting : NameSet) (declName : Name) (indVal : InductiveVal) : IO Bool := do
    if visiting.contains declName then
      return false
    if let some cached := (← indMemo.get)[declName]? then
      return cached
    let useFuel := if visiting.isEmpty then 24 else fuel
    let visiting' := visiting.insert declName
    let mut found := false
    for ctorName in indVal.ctors do
      if let some (.ctorInfo ctorVal) := env.find? ctorName then
        if ← checkCtorFields useFuel visiting' indVal.numParams 0 ctorVal.type then
          found := true
          break
      else
        found := true
        break
    if visiting.isEmpty then
      indMemo.modify (·.insert declName found)
    return found

  checkCtorFields (fuel : Nat) (visiting : NameSet) (remParams : Nat) (fieldDepth : Nat) (e : Expr) : IO Bool := do
    match e.consumeMData with
    | .forallE _ d b _ =>
      if remParams > 0 then
        checkCtorFields fuel visiting (remParams - 1) fieldDepth b
      else
        let fieldHas ← match d with
          | .bvar idx => pure (decide (idx < fieldDepth))
          | _ => checkType fuel visiting (some fieldDepth) d
        if fieldHas then
          return true
        checkCtorFields fuel visiting 0 (fieldDepth + 1) b
    | _ => return false

  checkArgsByType (fuel : Nat) (visiting : NameSet) (paramDepth : Option Nat) (ty : Expr) (args : Array Expr) : IO Bool := do
    let mut curTy := ty
    for a in args do
      match curTy.consumeMData with
      | .forallE _ paramTy body _ =>
        curTy := body
        if mayReturnSort env 4 paramTy then
          if ← checkType fuel visiting paramDepth a then
            return true
      | _ =>
        if ← checkType fuel visiting paramDepth a then
          return true
    return false

  checkType (fuel : Nat) (visiting : NameSet) (paramDepth : Option Nat) (e : Expr) : IO Bool := do
    match fuel with
    | 0 => return true
    | fuel + 1 =>
      match e with
      | .lit _ => return false
      | .sort _ => return true
      | .mdata _ b => checkType fuel visiting paramDepth b
      | .lam _ _ b _ => checkType fuel visiting (paramDepth.map (· + 1)) b
      | .bvar idx =>
        match paramDepth with
        | some fd => return idx < fd
        | none => return true
      | .forallE _ d b _ =>
        if typeMayBeClass env fuel d then
          return true
        if ← checkType fuel visiting paramDepth d then
          return true
        checkType fuel visiting (paramDepth.map (· + 1)) b
      | .const declName _ =>
        match env.find? declName with
        | some (.inductInfo indVal) =>
          if !dsimpProofs && isAppliedProp indVal.type 0 then
            return false
          checkInduct fuel visiting declName indVal
        | some (.defnInfo val) =>
          if !dsimpProofs && isAppliedProp val.type 0 then
            return false
          checkType fuel visiting none val.value
        | some (.axiomInfo _) | some (.opaqueInfo _) => return false
        | _ => return true
      | .app .. =>
        match e.getAppFn with
        | .const declName _ =>
          let args := e.getAppArgs
          match env.find? declName with
          | some (.inductInfo indVal) =>
            if !dsimpProofs && isAppliedProp indVal.type args.size then
              return false
            if ← checkArgsByType fuel visiting paramDepth indVal.type args then
              return true
            checkInduct fuel visiting declName indVal
          | some (.defnInfo val) =>
            if !dsimpProofs && isAppliedProp val.type args.size then
              return false
            if ← checkArgsByType fuel visiting paramDepth val.type args then
              return true
            checkType fuel visiting paramDepth (val.value.beta args)
          | some (.quotInfo val) =>
            if val.kind == .type && args.size == 2 then
              checkType fuel visiting paramDepth args[0]!
            else
              return true
          | some (.axiomInfo val) | some (.opaqueInfo val) =>
            if !dsimpProofs && isAppliedProp val.type args.size then
              return false
            checkArgsByType fuel visiting paramDepth val.type args
          | _ => return true
        | .bvar idx =>
          match paramDepth with
          | some fd =>
            if idx < fd then
              return true
            for a in e.getAppArgs do
              match a with
              | .bvar k =>
                if k >= fd then
                  return true
              | _ =>
                if ← checkType fuel visiting paramDepth a then
                  return true
            return false
          | none => return true
        | _ => return true
      | _ => return true

private def reduceProjPre? (e : Expr) (lazyLets : FVarIdMap Expr) (skipInstances : Bool) : SimpM (Option Expr) := do
  match e with
  | .proj _ i c =>
    let c := match c with
      | .fvar fid => (lazyLets.get? fid).getD c
      | _ => c
    withSimpMetaConfig <| projectCore? c i
  | .app .. =>
    matchConst e.getAppFn (fun _ => pure none) fun cinfo _ => do
      match (← getProjectionFnInfo? cinfo.name) with
      | none => return none
      | some projInfo =>
        let numArgs := e.getAppNumArgs
        if numArgs <= projInfo.numParams then
          return none
        if skipInstances && numArgs > projInfo.numParams + 1 then
          return none
        let env ← getEnv
        withSimpMetaConfig do
          let major := e.getArg! projInfo.numParams
          if let .fvar fid := major then
            if let some v := lazyLets.get? fid then
              if isSyntacticCtorApp env v then
                let args := e.getAppArgs.set! projInfo.numParams v
                return (← reduceProjFn? (mkAppN e.getAppFn args))
              else
                return none
          if isSyntacticCtorApp env major then
            reduceProjFn? e
          else
            return none
  | _ => return none

private def countHeadLams (n : Nat) : Expr → Nat
  | .lam _ _ b _ => countHeadLams (n + 1) b
  | .mdata _ b => countHeadLams n b
  | _ => n

private def collectHeadLamDomains (n : Nat) (acc : Array Expr) : Expr → Array Expr
  | .lam _ d b _ =>
    if n == 0 then acc else collectHeadLamDomains (n - 1) (acc.push d) b
  | .mdata _ b => collectHeadLamDomains n acc b
  | _ => acc

private def countHeadForalls (n : Nat) : Expr → Nat
  | .forallE _ _ b _ => countHeadForalls (n + 1) b
  | .mdata _ b => countHeadForalls n b
  | _ => n

private def recMinorParamCounts (recVal : RecursorVal) : Option (Array Nat) := Id.run do
  let mut t := recVal.type
  for _ in *...(recVal.numParams + recVal.numMotives) do
    match t.consumeMData with
    | .forallE _ _ b _ => t := b
    | _ => return none
  let mut counts := Array.mkEmpty recVal.numMinors
  for _ in *...recVal.numMinors do
    match t.consumeMData with
    | .forallE _ d b _ =>
      counts := counts.push (countHeadForalls 0 d)
      t := b
    | _ => return none
  return some counts

private partial def reduceLazy (e : Expr) : SimpM Expr := do
  let cfg ← getConfig
  if !cfg.beta || !cfg.zeta then
    return ← reduce e
  let env ← getEnv
  let shouldZeta (nondep : Bool) : Bool := !nondep || cfg.zetaHave
  let substBound (bound : Array (Expr × Expr)) (t : Expr) : Expr :=
    if bound.isEmpty || !t.hasFVar then
      t
    else
      Id.run do
        let mut r := t
        let mut i := bound.size
        while i > 0 do
          i := i - 1
          let (x, v) := bound[i]!
          if r.containsFVar x.fvarId! then
            r := r.replaceFVar x v
        return r
  let rec substHeadLazy (lazyMap : FVarIdMap Expr) : Expr → Option Expr
    | .fvar fid => lazyMap.get? fid
    | .mdata md b => (substHeadLazy lazyMap b).map (.mdata md)
    | _ => none
  let rec go (lazyMap : FVarIdMap Expr) (bound : Array (Expr × Expr)) (cur : Expr) : SimpM Expr := withIncRecDepth do
    if !lazyMap.isEmpty then
      match cur with
      | .fvar fid =>
        if let some v := lazyMap.get? fid then
          return ← go lazyMap bound v
      | .mdata .. =>
        if let some v := substHeadLazy lazyMap cur then
          return ← go lazyMap bound v
      | .app .. =>
        if let some v := substHeadLazy lazyMap cur.getAppFn then
          return ← go lazyMap bound (mkAppN v cur.getAppArgs)
      | _ => pure ()
    if let .letE _ _ _ b nondep := cur then
      if shouldZeta nondep then
        let rec collectLets (curLazy : FVarIdMap Expr) (fvars : Array Expr)
            (curBound : Array (Expr × Expr)) (t : Expr) : SimpM Expr := do
          match t with
          | .letE n ty v b nondep =>
            if shouldZeta nondep then
              let tyInst := ty.instantiateRev fvars
              let vInst := v.instantiateRev fvars
              withLetDecl n tyInst vInst (nondep := nondep) fun x =>
                collectLets (curLazy.insert x.fvarId! vInst) (fvars.push x) (curBound.push (x, vInst)) b
            else
              go curLazy curBound (t.instantiateRev fvars)
          | t =>
            go curLazy curBound (t.instantiateRev fvars)
        return ← collectLets lazyMap #[] bound cur
      else if cfg.zetaUnused && !b.hasLooseBVars then
        return ← go lazyMap bound (consumeUnusedLet b)
      else
        return substBound bound cur
    let f := cur.getAppFn
    if f.isMVar then
      let cur' ← instantiateMVars cur
      if cur' != cur then
        return ← go lazyMap bound cur'
    let cur' ← withSimpMetaConfig do
      if f.isHeadBetaTargetFn false then
        return f.betaRev cur.getAppRevArgs
      if cfg.proj then
        if let .proj sName idx s := cur then
          let curForProj :=
            if !bound.isEmpty && s.hasFVar && !isSyntacticCtorApp env s then
              Expr.proj sName idx (substBound bound s)
            else
              cur
          if let some r ← reduceProj? curForProj then
            return r
        if cur.isApp then
          if let .const declName _ := f then
            if let some projInfo ← getProjectionFnInfo? declName then
              let curForProjFn :=
                if !bound.isEmpty && cur.getAppNumArgs > projInfo.numParams then
                  let major := cur.getArg! projInfo.numParams
                  if major.hasFVar && !isSyntacticCtorApp env major then
                    let args := cur.getAppArgs.set! projInfo.numParams (substBound bound major)
                    mkAppN f args
                  else
                    cur
                else
                  cur
              if let some r ← reduceProjFn? curForProjFn then
                return r
      if cfg.iota then
        let eClean := cur.consumeMData
        if eClean.isApp then
          if let .const declName _ := eClean.getAppFn then
            let curForIota ← do
              if bound.isEmpty || !eClean.hasFVar then
                pure cur
              else if let some info ← getMatcherInfo? declName then
                let args := eClean.getAppArgs
                let prefixSz := info.numParams + 1 + info.numDiscrs
                if args.size >= prefixSz + info.numAlts then
                  let mut argsMut := args
                  for i in *...prefixSz do
                    argsMut := argsMut.set! i (substBound bound argsMut[i]!)
                  pure (mkAppN eClean.getAppFn argsMut)
                else
                  pure cur
              else
                match env.find? declName with
                | some (.recInfo recVal) =>
                  let args := eClean.getAppArgs
                  let majorIdx := recVal.getMajorIdx
                  if args.size > majorIdx then
                    let mut argsMut := args
                    for i in *...recVal.numParams do
                      argsMut := argsMut.set! i (substBound bound argsMut[i]!)
                    for i in recVal.getFirstIndexIdx...majorIdx do
                      argsMut := argsMut.set! i (substBound bound argsMut[i]!)
                    let major := argsMut[majorIdx]!
                    if major.hasFVar && !isSyntacticCtorApp env major then
                      argsMut := argsMut.set! majorIdx (substBound bound major)
                    pure (mkAppN eClean.getAppFn argsMut)
                  else
                    pure cur
                | some (.quotInfo _) =>
                  pure (substBound bound eClean)
                | _ => pure cur
            if let some r ← reduceRecMatcher? curForIota then
              return r
      let curForUnfold :=
        if !bound.isEmpty && cur.hasFVar then
          match f with
          | .const fName _ =>
            if cfg.autoUnfold || hasSmartUnfoldingDecl env fName then
              substBound bound cur
            else
              cur
          | _ => cur
        else
          cur
      match (← unfold? curForUnfold) with
      | some r =>
        trace[Meta.Tactic.simp.rewrite] "unfold {.ofConst f}, {curForUnfold} ==> {r}"
        recordSimpTheorem (.decl f.constName!)
        return r
      | none => foldRawNatLit cur
    if cur' != cur then
      go lazyMap bound cur'
    else
      return substBound bound cur
  go {} #[] e

private def dsimpReduceLazy : DSimproc := fun e => do
  let mut eNew ← reduceLazy e
  if eNew.isFVar then
    eNew ← reduceFVar (← getConfig) (← getSimpTheorems) eNew
  if eNew != e then return .visit eNew else return .done e

private partial def dsimpTransformFast (input : Expr) (cache : ExprStructMap Expr)
    (cfg : Config) (pre post : DSimproc) : SimpM (Expr × ExprStructMap Expr) := do
  let env ← getEnv
  let dsimpProofs := backward.dsimp.proofs.get (← getOptions)
  let indMemo ← IO.mkRef ({} : Std.HashMap Name Bool)
  let usedLetOnly := cfg.zeta || cfg.zetaUnused
  let skipInstances := !cfg.instances
  let shouldZeta (nondep : Bool) : Bool := cfg.zeta && (!nondep || cfg.zetaHave)
  let shouldBeLazy (nondep : Bool) (t : Expr) : SimpM Bool := do
    if !shouldZeta nondep then
      return false
    if skipInstances then
      return !(← typeMayHideClassBinder env dsimpProofs indMemo t)
    return true
  let rec visit (lazyLets : FVarIdMap Expr) (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr :=
    checkCache { val := e : ExprStructEq } fun _ => Meta.withIncRecDepth do
      (Core.checkSystem "transform" : MetaM Unit)
      let rec visitPost (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr := do
        match (← post e) with
        | .done e      => pure e
        | .visit e     => visit lazyLets e
        | .continue e? => pure (e?.getD e)
      let rec visitLambda (fvars : Array Expr) (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr := do
        match e with
        | .lam n d b c =>
          withLocalDecl n c (← visit lazyLets (d.instantiateRev fvars)) fun x =>
            visitLambda (fvars.push x) b
        | e => visitPost (← mkLambdaFVars (usedLetOnly := usedLetOnly) fvars (← visit lazyLets (e.instantiateRev fvars)))
      let rec visitForall (fvars : Array Expr) (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr := do
        match e with
        | .forallE n d b c =>
          withLocalDecl n c (← visit lazyLets (d.instantiateRev fvars)) fun x =>
            visitForall (fvars.push x) b
        | e => visitPost (← mkForallFVars (usedLetOnly := usedLetOnly) fvars (← visit lazyLets (e.instantiateRev fvars)))
      let finishLazy (curLazy : FVarIdMap Expr) (fvars : Array Expr)
          (bound : Array (Expr × Expr × FVarIdMap Expr)) (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr := do
        let mut body ← visit curLazy (e.instantiateRev fvars)
        let mut replaced := false
        if !bound.isEmpty && body.hasFVar then
          let mut i := bound.size
          while i > 0 do
            i := i - 1
            let (x, v, outerLazy) := bound[i]!
            if body.containsFVar x.fvarId! then
              let vSimp ← visit outerLazy v
              body := body.replaceFVar x vSimp
              replaced := true
        if replaced then
          visit lazyLets body
        else
          visitPost body
      let rec visitLetLazy (curLazy : FVarIdMap Expr) (fvars : Array Expr)
          (bound : Array (Expr × Expr × FVarIdMap Expr)) (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr := do
        match e with
        | .letE n t v b nondep =>
          let tInst := t.instantiateRev fvars
          if ← shouldBeLazy nondep tInst then
            let vInst := v.instantiateRev fvars
            withLetDecl n tInst vInst (nondep := nondep) fun x =>
              visitLetLazy (curLazy.insert x.fvarId! vInst) (fvars.push x) (bound.push (x, vInst, curLazy)) b
          else
            finishLazy curLazy fvars bound e
        | e => finishLazy curLazy fvars bound e
      let rec visitLetEager (fvars : Array Expr) (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr := do
        match e with
        | .letE n t v b nondep =>
          let tInst := t.instantiateRev fvars
          if !(← shouldBeLazy nondep tInst) then
            withLetDecl n (← visit lazyLets tInst) (← visit lazyLets (v.instantiateRev fvars)) (nondep := nondep) fun x =>
              visitLetEager (fvars.push x) b
          else
            visitPost (← mkLetFVars (usedLetOnly := usedLetOnly) (generalizeNondepLet := false) fvars (← visit lazyLets (e.instantiateRev fvars)))
        | e =>
          visitPost (← mkLetFVars (usedLetOnly := usedLetOnly) (generalizeNondepLet := false) fvars (← visit lazyLets (e.instantiateRev fvars)))
      let visitApp (e : Expr) : MonadCacheT ExprStructEq Expr SimpM Expr :=
        e.withApp fun f args => do
        let fOrig := f
        let f ← visit lazyLets f
        if skipInstances then
          let infos := (← getFunInfoNArgs f args.size).paramInfo
          let mut args := args.toVector
          for h : i in *...args.size do
            let arg := args[i]
            if h : i < infos.size then
              let info := infos[i]
              if info.isInstance then
                if !fOrig.isConst then
                  throw <| Exception.internal dsimpFastBailExceptionId
                continue
              args := args.set i (← visit lazyLets arg)
            else
              args := args.set i (← visit lazyLets arg)
          visitPost (mkAppN f args.toArray)
        else
          visitPost (mkAppN f (← args.mapM (visit lazyLets)))
      let visitArgAt (argsMut : Array Expr) (infos : Array ParamInfo) (i : Nat) :
          MonadCacheT ExprStructEq Expr SimpM (Array Expr) := do
        let isInst := skipInstances && (if h : i < infos.size then infos[i].isInstance else false)
        if isInst then
          return argsMut
        else
          let a := argsMut[i]!
          let a' ← visit lazyLets a
          return if a' != a then argsMut.set! i a' else argsMut
      let preReduce? (e : Expr) : MonadCacheT ExprStructEq Expr SimpM TransformStep := do
        if !lazyLets.isEmpty then
          match e with
          | .fvar fid =>
            if let some v := lazyLets.get? fid then
              if v != e then return .visit v
          | .app .. =>
            if let .fvar fid := e.getAppFn then
              if let some v := lazyLets.get? fid then
                let e' := mkAppN v e.getAppArgs
                if e' != e then return .visit e'
          | _ => pure ()
        let f := e.getAppFn
        if f.isMVar then
          let e' ← instantiateMVars e
          if e' != e then return .visit e'
        if cfg.beta && f.isHeadBetaTargetFn false then
          let args := e.getAppArgs
          let numConsumed := min (countHeadLams 0 f) args.size
          if numConsumed > 0 && (!skipInstances || args.size == numConsumed) then
            let mut bailBeta := false
            if skipInstances then
              for d in collectHeadLamDomains numConsumed #[] f do
                if ← typeMayHideClassBinder env dsimpProofs indMemo d then
                  bailBeta := true
                  break
            if !bailBeta then
              let mut argsMut := args
              if skipInstances then
                let infos := (← getFunInfoNArgs f numConsumed).paramInfo
                if infos.any (·.isInstance) then
                  throw <| Exception.internal dsimpFastBailExceptionId
                for i in *...numConsumed do
                  argsMut ← visitArgAt argsMut infos i
              else
                for i in *...numConsumed do
                  let a := argsMut[i]!
                  let a' ← visit lazyLets a
                  if a' != a then
                    argsMut := argsMut.set! i a'
              let e' := f.betaRev argsMut.reverse
              if e' != e then return .visit e'
        if cfg.proj then
          if let some e' ← reduceProjPre? e lazyLets skipInstances then
            if e' != e then return .visit e'
        if cfg.iota && e.isApp then
          if let .const declName _ := f then
            if let some info ← getMatcherInfo? declName then
              let args := e.getAppArgs
              let prefixSz := info.numParams + 1 + info.numDiscrs
              let arity := prefixSz + info.numAlts
              if args.size >= arity && (!skipInstances || args.size == arity) then
                let infos ← if skipInstances then pure (← getFunInfoNArgs f prefixSz).paramInfo else pure #[]
                let mut argsMut := args
                for i in *...info.numParams do
                  argsMut ← visitArgAt argsMut infos i
                for i in (info.numParams + 1)...prefixSz do
                  argsMut ← visitArgAt argsMut infos i
                let matApp := if argsMut.size == arity then mkAppN f argsMut else mkAppN f argsMut[*...arity]
                if let .reduced r ← withSimpMetaConfig <| reduceMatcher? matApp then
                  let mut bailMatch := false
                  if skipInstances then
                    let altParams := info.altNumParams
                    for j in *...info.numAlts do
                      let alt := args[prefixSz + j]!
                      let numAltParams := altParams[j]!
                      if countHeadLams 0 alt < numAltParams then
                        bailMatch := true
                        break
                      for d in collectHeadLamDomains numAltParams #[] alt do
                        if ← typeMayHideClassBinder env dsimpProofs indMemo d then
                          bailMatch := true
                          break
                      if bailMatch then break
                  if !bailMatch then
                    let e' := if args.size == arity then r else mkAppN r args[arity...*]
                    if e' != e then return .visit e'
            else
              match env.find? declName with
              | some (.recInfo recVal) =>
                let args := e.getAppArgs
                let majorIdx := recVal.getMajorIdx
                let arity := majorIdx + 1
                if args.size >= arity && (!skipInstances || args.size == arity) then
                  let infos ← if skipInstances then pure (← getFunInfoNArgs f arity).paramInfo else pure #[]
                  let mut argsMut := args
                  for i in *...recVal.numParams do
                    argsMut ← visitArgAt argsMut infos i
                  for i in recVal.getFirstIndexIdx...arity do
                    argsMut ← visitArgAt argsMut infos i
                  let recApp := if argsMut.size == arity then mkAppN f argsMut else mkAppN f argsMut[*...arity]
                  if let some r ← withSimpMetaConfig <| reduceRecMatcher? recApp then
                    let mut bailRec := false
                    if skipInstances then
                      match recMinorParamCounts recVal with
                      | none => bailRec := true
                      | some minorCounts =>
                        for j in *...recVal.numMinors do
                          let minor := args[recVal.numParams + recVal.numMotives + j]!
                          let numMinorParams := minorCounts[j]!
                          if countHeadLams 0 minor < numMinorParams then
                            bailRec := true
                            break
                          for d in collectHeadLamDomains numMinorParams #[] minor do
                            if ← typeMayHideClassBinder env dsimpProofs indMemo d then
                              bailRec := true
                              break
                          if bailRec then break
                    if !bailRec then
                      let e' := if args.size == arity then r else mkAppN r args[arity...*]
                      if e' != e then return .visit e'
              | some (.defnInfo _) =>
                if isCasesOnRecursor env declName then
                  if let some (.inductInfo indVal) := env.find? declName.getPrefix then
                    if indVal.all.length == 1 then
                      let args := e.getAppArgs
                      let majorIdx := indVal.numParams + 1 + indVal.numIndices
                      let arity := majorIdx + 1 + indVal.numCtors
                      if args.size >= arity && (!skipInstances || args.size == arity) then
                        let infos ← if skipInstances then pure (← getFunInfoNArgs f (majorIdx + 1)).paramInfo else pure #[]
                        let mut argsMut := args
                        for i in *...indVal.numParams do
                          argsMut ← visitArgAt argsMut infos i
                        for i in (indVal.numParams + 1)...(majorIdx + 1) do
                          argsMut ← visitArgAt argsMut infos i
                        let casesApp := if argsMut.size == arity then mkAppN f argsMut else mkAppN f argsMut[*...arity]
                        if let some r ← withSimpMetaConfig <| reduceRecMatcher? casesApp then
                          let mut bailCases := false
                          if skipInstances then
                            let mut j := 0
                            for ctorName in indVal.ctors do
                              if let some (.ctorInfo ctorVal) := env.find? ctorName then
                                let minor := args[majorIdx + 1 + j]!
                                let numMinorParams := ctorVal.numFields
                                if countHeadLams 0 minor < numMinorParams then
                                  bailCases := true
                                  break
                                for d in collectHeadLamDomains numMinorParams #[] minor do
                                  if ← typeMayHideClassBinder env dsimpProofs indMemo d then
                                    bailCases := true
                                    break
                                if bailCases then break
                              else
                                bailCases := true
                                break
                              j := j + 1
                          if !bailCases then
                            let e' := if args.size == arity then r else mkAppN r args[arity...*]
                            if e' != e then return .visit e'
              | _ => pure ()
        if let .letE _ _ _ b nondep := e then
          if !shouldZeta nondep && cfg.zetaUnused && !b.hasLooseBVars then
            let e' := consumeUnusedLet b
            if e' != e then return .visit e'
        if e.isRawNatLit then
          let e' ← foldRawNatLit e
          if e' != e then return .visit e'
        return .continue
      match (← pre e) with
      | .done e  => pure e
      | .visit e => visit lazyLets e
      | .continue e? =>
        let e := e?.getD e
        match (← preReduce? e) with
        | .done e' => return e'
        | .visit e' => return (← visit lazyLets e')
        | .continue e''? =>
        let e := e''?.getD e
        match e with
        | .forallE ..    => visitForall #[] e
        | .lam ..        => visitLambda #[] e
        | .letE _ t _ _ nondep =>
          if ← shouldBeLazy nondep t then
            visitLetLazy lazyLets #[] #[] e
          else
            visitLetEager #[] e
        | .app ..        => visitApp e
        | .mdata _ b     => visitPost (e.updateMData! (← visit lazyLets b))
        | .proj _ _ b    => visitPost (e.updateProj! (← visit lazyLets b))
        | _              => visitPost e
  StateRefT'.run (visit {} input) cache

set_option compiler.exportBorrowAnnotation true in
@[export lean_dsimp]
private partial def dsimpImpl (e : Expr) : SimpM Expr := do
  let cfg ← getConfig
  unless cfg.dsimp do
    return e
  let m ← getMethods
  let pre := m.dpre >> doNotVisitOfNat >> doNotVisitOfScientific >> doNotVisitCharLit >> doNotVisitProofs
  let post := m.dpost >> dsimpReduce
  withInDSimpWithCache fun cache => do
    transformWithCache e cache
      (usedLetOnly := cfg.zeta || cfg.zetaUnused)
      (skipInstances := !cfg.instances)
      (pre := pre)
      (post := post)

private partial def dsimpFast (e : Expr) : SimpM Expr := do
  let cfg ← getConfig
  unless cfg.dsimp do
    return e
  let s0 ← get
  let pre :=
    doNotVisitNoPost isOfNatNatLit ``OfNat.ofNat >>
    doNotVisitNoPost isOfScientificLit ``OfScientific.ofScientific >>
    doNotVisitNoPost isCharLit ``Char.ofNat >>
    doNotVisitProofs
  try
    withInDSimpWithCache fun cache =>
      dsimpTransformFast e cache cfg pre dsimpReduceLazy
  catch ex =>
    match ex with
    | .internal id _ =>
      if id == dsimpFastBailExceptionId then
        set s0
        let r ← dsimpImpl e
        modify fun s => { s with dsimpCache := {} }
        return r
      else
        throw ex
    | _ => throw ex

def visitFn (e : Expr) : SimpM Result := do
  let f := e.getAppFn
  let fNew ← simp f
  if fNew.expr == f then
    return { expr := e }
  else
    let args := e.getAppArgs
    let eNew := mkAppN fNew.expr args
    if fNew.proof?.isNone then return { expr := eNew }
    let mut proof ← fNew.getProof
    for arg in args do
      proof ← Meta.mkCongrFun proof arg
    return { expr := eNew, proof? := proof }

def congrDefault (e : Expr) : SimpM Result := do
  if let some result ← tryAutoCongrTheorem? e then
    result.mkEqTrans (← visitFn result.expr)
  else
    withParent e <| simpAppUsingCongr e

/-- Process the given congruence theorem hypothesis. Return true if it made "progress". -/
def processCongrHypothesis (h : Expr) (hType : Expr) : SimpM Bool := do
  forallTelescopeReducing hType fun xs hType => withNewLemmas xs do
    let lhs ← instantiateMVars hType.appFn!.appArg!
    let r ← simp lhs
    let rhs := hType.appArg!
    rhs.withApp fun m zs => do
      let val ← mkLambdaFVars zs r.expr
      unless (← withSimpMetaConfig <| isDefEq m val) do
        throwCongrHypothesisFailed
      let mut proof ← r.getProof
      if hType.isAppOf ``Iff then
        try proof ← mkIffOfEq proof
        catch _ => throwCongrHypothesisFailed
      unless (← isDefEq h (← mkLambdaFVars xs proof)) do
        throwCongrHypothesisFailed
      /- We used to return `false` if `r.proof? = none` (i.e., an implicit `rfl` proof) because we
          assumed `dsimp` would also be able to simplify the term, but this is not true
          for non-trivial user-provided theorems.
          Example:
          ```
          @[congr] theorem image_congr {f g : α → β} {s : Set α} (h : ∀ a, mem a s → f a = g a) : image f s = image g s :=
          ...

          example {Γ: Set Nat}: (image (Nat.succ ∘ Nat.succ) Γ) = (image (fun a => a.succ.succ) Γ) := by
            simp only [Function.comp_apply]
          ```
          `Function.comp_apply` is a `rfl` theorem, but `dsimp` will not apply it because the composition
          is not fully applied. See comment at issue #1113

          Thus, we have an extra check now if `xs.size > 0`. TODO: refine this test.
      -/
      return r.proof?.isSome || (xs.size > 0 && lhs != r.expr)

/-- Try to rewrite `e` children using the given congruence theorem -/
def trySimpCongrTheorem? (c : SimpCongrTheorem) (e : Expr) : SimpM (Option Result) := withNewMCtxDepth do withParent e do
  recordCongrTheorem c.theoremName
  trace[Debug.Meta.Tactic.simp.congr] "{c.theoremName}, {e}"
  let thm ← mkConstWithFreshMVarLevels c.theoremName
  let thmType ← inferType thm
  let thmHasBinderNameHint := thmType.hasBinderNameHint
  let (xs, bis, type) ← forallMetaTelescopeReducing thmType
  if c.hypothesesPos.any (· ≥ xs.size) then
    return none
  let isIff := type.isAppOf ``Iff
  let lhs := type.appFn!.appArg!
  let rhs := type.appArg!
  let numArgs := lhs.getAppNumArgs
  let mut e := e
  let mut extraArgs := #[]
  if e.getAppNumArgs > numArgs then
    let args := e.getAppArgs
    e := mkAppN e.getAppFn args[*...numArgs]
    extraArgs := args[numArgs...*].toArray
  if (← withSimpMetaConfig <| isDefEq lhs e) then
    let mut modified := false
    for i in c.hypothesesPos do
      let h := xs[i]!
      let hType ← instantiateMVars (← inferType h)
      let hType ← if thmHasBinderNameHint then hType.resolveBinderNameHint else pure hType
      try
        if (← processCongrHypothesis h hType) then
          modified := true
      catch _ =>
        trace[Meta.Tactic.simp.congr] "processCongrHypothesis {c.theoremName} failed {hType}"
        -- Remark: we don't need to check ex.isMaxRecDepth anymore since `try .. catch ..`
        -- does not catch runtime exceptions by default.
        return none
    unless modified do
      trace[Meta.Tactic.simp.congr] "{c.theoremName} not modified"
      return none
    unless (← synthesizeArgs (.decl c.theoremName) bis xs) do
      trace[Meta.Tactic.simp.congr] "{c.theoremName} synthesizeArgs failed"
      return none
    let eNew ← instantiateMVars rhs
    let mut proof ← instantiateMVars (mkAppN thm xs)
    if isIff then
      try proof ← mkAppM ``propext #[proof]
      catch _ => return none
    if (← hasAssignableMVar proof <||> hasAssignableMVar eNew) then
      trace[Meta.Tactic.simp.congr] "{c.theoremName} has unassigned metavariables"
      return none
    congrArgs { expr := eNew, proof? := proof } extraArgs
  else
    return none

def congr (e : Expr) : SimpM Result := do
  let f := e.getAppFn
  if f.isConst then
    let congrThms ← getSimpCongrTheorems
    let cs := congrThms.get f.constName!
    for c in cs do
      match (← trySimpCongrTheorem? c e) with
      | none   => pure ()
      | some r => return r
    /-
    `trySimpCongrTheorem?` also returns `none` when `c` is applicable to `e`, but its hypotheses
    did not change anything. `congrDefault` is still needed in this case because `c` may not have
    a hypothesis for every argument of `e`. However, the arguments covered by `c` are visited
    twice. The second visit is a cache hit only if the first one did not use a fresh cache
    (see `withNewLemmas`). The cache is fresh when `contextual := true` or the discharger is not
    well-behaved (see `Methods.wellBehavedDischarge`). Then, `simp` takes time exponential in the
    nesting depth of terms such as `if c₁ then a₁ else if c₂ then a₂ else ...`.
    -/
    congrDefault e
  else
    congrDefault e

def simpApp (e : Expr) : SimpM Result := do
  if isOfNatNatLit e || isOfScientificLit e || isCharLit e then
    -- Recall that we fold "orphan" kernel Nat literals `n` into `OfNat.ofNat n`
    return { expr := e }
  else
    congr e

def simpStep (e : Expr) : SimpM Result := do
  match e with
  | .mdata m e   => let r ← simp e; return { r with expr := mkMData m r.expr }
  | .proj ..     => simpProj e
  | .app ..      => simpApp e
  | .lam ..      => simpLambda e
  | .forallE ..  => simpForall e
  | .letE ..     => simpLet e
  | .const ..    => simpConst e
  | .bvar ..     => unreachable!
  | .sort ..     => return { expr := e }
  | .lit ..      => return { expr := e }
  | .mvar ..     => return { expr := (← instantiateMVars e) }
  | .fvar ..     => return { expr := (← reduceFVar (← getConfig) (← getSimpTheorems) e) }

def cacheResult (e : Expr) (cfg : Config) (r : Result) : SimpM Result := do
  if cfg.memoize && r.cache then
    modify fun s => { s with cache := s.cache.insert e r }
  return r

partial def simpLoop (e : Expr) : SimpM Result := withIncRecDepth do
  let cfg ← getConfig
  if cfg.memoize then
    let cache := (← get).cache
    if let some result := cache.find? e then
      return result
  if (← get).numSteps > cfg.maxSteps then
    throwError "`simp` failed: maximum number of steps exceeded"
  else
    checkSystem "simp"
    modify fun s => { s with numSteps := s.numSteps + 1 }
    match (← pre e) with
    | .done r  => cacheResult e cfg r
    | .visit r => cacheResult e cfg (← r.mkEqTrans (← simpLoop r.expr))
    | .continue none => visitPreContinue cfg { expr := e }
    | .continue (some r) => visitPreContinue cfg r
where
  visitPreContinue (cfg : Config) (r : Result) : SimpM Result := do
    let eNew ← reduceStep r.expr
    if eNew != r.expr then
      trace[Debug.Meta.Tactic.simp] "reduceStep (pre) {e} => {eNew}"
      let r := { r with expr := eNew }
      cacheResult e cfg (← r.mkEqTrans (← simpLoop r.expr))
    else
      let r ← r.mkEqTrans (← simpStep r.expr)
      visitPost cfg r
  visitPost (cfg : Config) (r : Result) : SimpM Result := do
    match (← post r.expr) with
    | .done r' => cacheResult e cfg (← r.mkEqTrans r')
    | .continue none => visitPostContinue cfg r
    | .visit r' | .continue (some r') => visitPostContinue cfg (← r.mkEqTrans r')
  visitPostContinue (cfg : Config) (r : Result) : SimpM Result := do
    let mut r := r
    unless cfg.singlePass || e == r.expr do
      r ← r.mkEqTrans (← simpLoop r.expr)
    cacheResult e cfg r

set_option compiler.exportBorrowAnnotation true in
@[export lean_simp]
def simpImpl (e : Expr) : SimpM Result := withIncRecDepth do
  if (← isProof e) then
    return { expr := e }
  trace[Meta.Tactic.simp.heads] "{repr e.toHeadIndex}"
  simpLoop e

@[inline] def withCatchingRuntimeEx (x : SimpM α) : SimpM α := do
  if (← getConfig).catchRuntime then
    tryCatchRuntimeEx x
      fun ex => do
        reportDiag (← get).diag
        if ex.isRuntime then
          throwNestedTacticEx `simp ex
        else
          throw ex
  else
    x

/--
For `rfl` theorems and simprocs, there might not be an explicit reference in the proof term, so
we record (all non-builtin) usages explicitly.
-/
private def recordSimpUses (s : State) : MetaM Unit := do
  for (thm, _) in s.usedTheorems.map do
    if let .decl declName .. := thm then
      if !(← isBuiltinSimproc declName) then
        recordExtraModUseFromDecl (isMeta := false) declName

def mainCore (e : Expr) (ctx : Context) (s : State := {}) (methods : Methods := {}) : MetaM (Result × State) := do
  let (r, s) ← SimpM.run ctx s methods <| withCatchingRuntimeEx <| simp e
  recordSimpUses s
  return (r, s)

def main (e : Expr) (ctx : Context) (stats : Stats := {}) (methods : Methods := {}) : MetaM (Result × Stats) := do
  let (r, s) ← mainCore e ctx { stats with } methods
  return (r, { s with })

def dsimpMainCore (e : Expr) (ctx : Context) (s : State := {}) (methods : Methods := {}) : MetaM (Expr × State) := do
  let (r, s) ← SimpM.run ctx s methods <| withCatchingRuntimeEx <| dsimp e
  recordSimpUses s
  return (r, s)

private def dsimpMainCoreWithSimprocs (e : Expr) (ctx : Context) (s : State) (simprocs : SimprocsArray)
    (methods : Methods) : MetaM (Expr × State) := do
  let useFast := canUseFastDSimp ctx simprocs (← getOptions) &&
    !(← isDiagnosticsEnabled) &&
    !(← isTracingEnabledFor `Debug.Meta.Tactic.simp) &&
    !(← isTracingEnabledFor `Meta.Tactic.simp.rewrite)
  let (r, s) ← SimpM.run ctx s methods <| withCatchingRuntimeEx <|
    if useFast then dsimpFast e else dsimp e
  recordSimpUses s
  return (r, s)

def dsimpMain (e : Expr) (ctx : Context) (stats : Stats := {}) (methods : Methods := {}) : MetaM (Expr × Stats) := do
  let (r, s) ← dsimpMainCore e ctx { stats with } methods
  return (r, { s with })

end Simp
open Simp (SimprocsArray Stats)

/--
Simplifies `e`.

`wellBehavedDischarge` is ignored if `discharge?` is `none`: the default discharger is used, and it
is well-behaved. If `discharge?` is provided, `wellBehavedDischarge` must be `true` only if it is a
well-behaved discharger. See `Simp.Methods.wellBehavedDischarge`.
-/
def simpCore (e : Expr) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (s : Simp.State := {}) (wellBehavedDischarge := false) : MetaM (Simp.Result × Simp.State) := do profileitM Exception "simp" (← getOptions) do
  match discharge? with
  | none   => Simp.mainCore e ctx s (methods := Simp.mkDefaultMethodsCore simprocs)
  | some d => Simp.mainCore e ctx s (methods := Simp.mkMethods simprocs d wellBehavedDischarge)

/-- Simplifies `e`. `wellBehavedDischarge` is ignored if `discharge?` is `none`. See `simpCore`. -/
def simp (e : Expr) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (stats : Stats := {}) (wellBehavedDischarge := false) : MetaM (Simp.Result × Stats) := do profileitM Exception "simp" (← getOptions) do
  let (r, s) ← simpCore e ctx simprocs discharge? { stats with } wellBehavedDischarge
  return (r, { s with })

def dsimp (e : Expr) (ctx : Simp.Context) (simprocs : SimprocsArray := #[])
    (stats : Stats := {}) : MetaM (Expr × Stats) := do profileitM Exception "dsimp" (← getOptions) do
  let (r, s) ← Simp.dsimpMainCoreWithSimprocs e ctx { stats with } simprocs (methods := Simp.mkDefaultMethodsCore simprocs)
  return (r, { s with })

/-- See `simpTarget`. This method assumes `mvarId` is not assigned, and we are already using `mvarId`s local context. -/
def simpTargetCore (mvarId : MVarId) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (mayCloseGoal := true) (stats : Stats := {}) (wellBehavedDischarge := false) : MetaM (Option MVarId × Stats) := do
  let target ← instantiateMVars (← mvarId.getType)
  let (r, stats) ← simp target ctx simprocs discharge? stats wellBehavedDischarge
  if mayCloseGoal && r.expr.isTrue then
    match r.proof? with
    | some proof => mvarId.assign (← mkOfEqTrue proof)
    | none => mvarId.assign (mkConst ``True.intro)
    return (none, stats)
  else
    return (← applySimpResultToTarget mvarId target r, stats)

/--
  Simplify the given goal target (aka type). Return `none` if the goal was closed. Return `some mvarId'` otherwise,
  where `mvarId'` is the simplified new goal.

  `wellBehavedDischarge` is ignored if `discharge?` is `none`. See `simpCore`. -/
def simpTarget (mvarId : MVarId) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (mayCloseGoal := true) (stats : Stats := {}) (wellBehavedDischarge := false) : MetaM (Option MVarId × Stats) :=
  mvarId.withContext do
    mvarId.checkNotAssigned `simp
    simpTargetCore mvarId ctx simprocs discharge? mayCloseGoal stats wellBehavedDischarge

/--
Applies the result `r` for `type` (which is inhabited by `val`). Returns `none` if the goal was closed. Returns `some (val', type')`
otherwise, where `val' : type'` and `type'` is the simplified `type`.

This method assumes `mvarId` is not assigned, and we are already using `mvarId`s local context. -/
def applySimpResult (mvarId : MVarId) (val : Expr) (type : Expr) (r : Simp.Result) (mayCloseGoal := true) : MetaM (Option (Expr × Expr)) := do
  if mayCloseGoal && r.expr.isFalse then
    match r.proof? with
    | some eqProof => mvarId.assign (← mkFalseElim (← mvarId.getType) (mkApp4 (mkConst ``Eq.mp [Level.zero]) type r.expr eqProof val))
    | none => mvarId.assign (← mkFalseElim (← mvarId.getType) val)
    return none
  else
    match r.proof? with
    | some eqProof =>
      let u ← getLevel type
      return some (mkApp4 (mkConst ``Eq.mp [u]) type r.expr eqProof val, r.expr)
    | none =>
      if r.expr != type then
        return some ((← mkExpectedTypeHint val r.expr), r.expr)
      else
        return some (val, r.expr)

def applySimpResultToFVarId (mvarId : MVarId) (fvarId : FVarId) (r : Simp.Result) (mayCloseGoal : Bool) : MetaM (Option (Expr × Expr)) := do
  let localDecl ← fvarId.getDecl
  applySimpResult mvarId (mkFVar fvarId) localDecl.type r mayCloseGoal

/--
  Simplify `prop` (which is inhabited by `proof`). Return `none` if the goal was closed. Return `some (proof', prop')`
  otherwise, where `proof' : prop'` and `prop'` is the simplified `prop`.

  This method assumes `mvarId` is not assigned, and we are already using `mvarId`s local context.

  `wellBehavedDischarge` is ignored if `discharge?` is `none`. See `simpCore`. -/
def simpStep (mvarId : MVarId) (proof : Expr) (prop : Expr) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (mayCloseGoal := true) (stats : Stats := {}) (wellBehavedDischarge := false) : MetaM (Option (Expr × Expr) × Stats) := do
  let (r, stats) ← simp prop ctx simprocs discharge? stats wellBehavedDischarge
  return (← applySimpResult mvarId proof prop r (mayCloseGoal := mayCloseGoal), stats)

def applySimpResultToLocalDeclCore (mvarId : MVarId) (fvarId : FVarId) (r : Option (Expr × Expr)) : MetaM (Option (FVarId × MVarId)) := do
  match r with
  | none => return none
  | some (value, type') =>
    let localDecl ← fvarId.getDecl
    if localDecl.type != type' then
      let mvarId ← mvarId.assert localDecl.userName type' value
      let mvarId ← mvarId.tryClear localDecl.fvarId
      let (fvarId, mvarId) ← mvarId.intro1P
      return some (fvarId, mvarId)
    else
      return some (fvarId, mvarId)

/--
  Simplify `simp` result to the given local declaration. Return `none` if the goal was closed.
  This method assumes `mvarId` is not assigned, and we are already using `mvarId`s local context. -/
def applySimpResultToLocalDecl (mvarId : MVarId) (fvarId : FVarId) (r : Simp.Result) (mayCloseGoal : Bool) : MetaM (Option (FVarId × MVarId)) := do
  if r.proof?.isNone then
    -- New result is definitionally equal to input. Thus, we can avoid creating a new variable if there are dependencies
    let mvarId ← mvarId.replaceLocalDeclDefEq fvarId r.expr
    if mayCloseGoal && r.expr.isFalse then
      mvarId.assign (← mkFalseElim (← mvarId.getType) (mkFVar fvarId))
      return none
    else
      return some (fvarId, mvarId)
  else
    applySimpResultToLocalDeclCore mvarId fvarId (← applySimpResultToFVarId mvarId fvarId r mayCloseGoal)

/--
Simplifies the type of the local declaration `fvarId`. Returns `none` if the goal was closed.

`wellBehavedDischarge` is ignored if `discharge?` is `none`. See `simpCore`.
-/
def simpLocalDecl (mvarId : MVarId) (fvarId : FVarId) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (mayCloseGoal := true) (stats : Stats := {}) (wellBehavedDischarge := false) : MetaM (Option (FVarId × MVarId) × Stats) := do
  mvarId.withContext do
    mvarId.checkNotAssigned `simp
    let type ← instantiateMVars (← fvarId.getType)
    let (r, stats) ← simpStep mvarId (mkFVar fvarId) type ctx simprocs discharge? mayCloseGoal stats wellBehavedDischarge
    return (← applySimpResultToLocalDeclCore mvarId fvarId r, stats)

def simpGoal (mvarId : MVarId) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (simplifyTarget : Bool := true) (fvarIdsToSimp : Array FVarId := #[])
    (stats : Stats := {}) : MetaM (Option (Array FVarId × MVarId) × Stats) := do
  mvarId.withContext do
    mvarId.checkNotAssigned `simp
    let mut mvarIdNew := mvarId
    let mut toAssert := #[]
    let mut replaced := #[]
    let mut stats := stats
    for fvarId in fvarIdsToSimp do
      let localDecl ← fvarId.getDecl
      let type ← instantiateMVars localDecl.type
      let ctx := ctx.setSimpTheorems <| ctx.simpTheorems.eraseTheorem (.fvar localDecl.fvarId)
      let (r, stats') ← simp type ctx simprocs discharge? stats
      stats := stats'
      match r.proof? with
      | some _ => match (← applySimpResult mvarIdNew (mkFVar fvarId) type r) with
        | none => return (none, stats)
        | some (value, type) => toAssert := toAssert.push { userName := localDecl.userName, type := type, value := value }
      | none =>
        if r.expr.isFalse then
          mvarIdNew.assign (← mkFalseElim (← mvarIdNew.getType) (mkFVar fvarId))
          return (none, stats)
        -- TODO: if there are no forwards dependencies we may consider using the same approach we used when `r.proof?` is a `some ...`
        -- Reason: it introduces a `mkExpectedTypeHint`
        mvarIdNew ← mvarIdNew.replaceLocalDeclDefEq fvarId r.expr
        replaced := replaced.push fvarId
    if simplifyTarget then
      match (← simpTarget mvarIdNew ctx simprocs discharge? (stats := stats)) with
      | (none, stats') => return (none, stats')
      | (some mvarIdNew', stats') => mvarIdNew := mvarIdNew'; stats := stats'
    let (fvarIdsNew, mvarIdNew') ← mvarIdNew.assertHypotheses toAssert
    mvarIdNew := mvarIdNew'
    let toClear := fvarIdsToSimp.filter fun fvarId => !replaced.contains fvarId
    mvarIdNew ← mvarIdNew.tryClearMany toClear
    if ctx.config.failIfUnchanged && mvarId == mvarIdNew then
      throwError "`simp` made no progress"
    return (some (fvarIdsNew, mvarIdNew), stats)

def simpTargetStar (mvarId : MVarId) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (discharge? : Option Simp.Discharge := none)
    (stats : Stats := {}) : MetaM (TacticResultCNM × Stats) := mvarId.withContext do
  let mut ctx := ctx
  for h in (← getPropHyps) do
    let localDecl ← h.getDecl
    let proof  := localDecl.toExpr
    let simpTheorems ← ctx.simpTheorems.addTheorem (.fvar h) proof (config := ctx.indexConfig)
    ctx := ctx.setSimpTheorems simpTheorems
  match (← simpTarget mvarId ctx simprocs discharge? (stats := stats)) with
  | (none, stats) => return (TacticResultCNM.closed, stats)
  | (some mvarId', stats') =>
    if (← mvarId.getType) == (← mvarId'.getType) then
      return (TacticResultCNM.noChange, stats)
    else
      return (TacticResultCNM.modified mvarId', stats')

def dsimpGoal (mvarId : MVarId) (ctx : Simp.Context) (simprocs : SimprocsArray := #[]) (simplifyTarget : Bool := true) (fvarIdsToSimp : Array FVarId := #[])
    (stats : Stats := {}) : MetaM (Option MVarId × Stats) := do
   mvarId.withContext do
    mvarId.checkNotAssigned `simp
    let mut mvarIdNew := mvarId
    let mut s : Simp.State := { stats with }
    let methods := Simp.mkDefaultMethodsCore simprocs
    let shareDSimpCache :=
      simprocs.all (fun sp => sp.pre.root.isEmpty && sp.post.root.isEmpty) &&
      !(← isDiagnosticsEnabled) &&
      !(← isTracingEnabledFor `Meta.Tactic.simp.rewrite) &&
      !(← isTracingEnabledFor `Debug.Meta.Tactic.simp)
    for fvarId in fvarIdsToSimp do
      if !shareDSimpCache then
        s := { s with dsimpCache := {} }
      let type ← instantiateMVars (← fvarId.getType)
      let (typeNew, s') ← profileitM Exception "dsimp" (← getOptions) do
        Simp.dsimpMainCoreWithSimprocs type ctx s simprocs methods
      s := s'
      if typeNew.isFalse then
        mvarIdNew.assign (← mkFalseElim (← mvarIdNew.getType) (mkFVar fvarId))
        return (none, { s with })
      if typeNew != type then
        mvarIdNew ← mvarIdNew.replaceLocalDeclDefEq fvarId typeNew
        s := { s with cache := {}, congrCache := {}, dsimpCache := {} }
    if simplifyTarget then
      if !shareDSimpCache then
        s := { s with dsimpCache := {} }
      let target ← mvarIdNew.getType
      let (targetNew, s') ← profileitM Exception "dsimp" (← getOptions) do
        Simp.dsimpMainCoreWithSimprocs target ctx s simprocs methods
      s := s'
      if targetNew.isTrue then
        mvarIdNew.assign (mkConst ``True.intro)
        return (none, { s with })
      if let some (_, lhs, rhs) := targetNew.consumeMData.eq? then
        if (← withReducible <| isDefEq lhs rhs) then
          mvarIdNew.assign (← mkEqRefl lhs)
          return (none, { s with })
      if target != targetNew then
        mvarIdNew ← mvarIdNew.replaceTargetDefEq targetNew
      pure () -- FIXME: bug in do notation if this is removed?
    if ctx.config.failIfUnchanged && mvarId == mvarIdNew then
      throwError "`dsimp` made no progress"
    return (some mvarIdNew, { s with })

end Lean.Meta
