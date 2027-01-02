import Lean

/-!
Regression tests for guarded top-down `dsimpFast`, `dsimpGoal` cross-hypothesis
cache sharing, `simpOnlyBuiltins` caching, and non-suppressed discharge attempts.
-/

namespace DsimpFastSoundness

open Lean Meta

class BoxInst (n : Nat) where
  value : Nat

instance makeBox (n : Nat) : BoxInst n where
  value := n

def operand (n : Nat) := n + 1
def observe (n : Nat) [BoxInst n] := BoxInst.value n
theorem observe_value (n : Nat) : @observe n (makeBox n) = n := rfl

-- 1. Beta / Let / Match / Cases / Delta / Pair / Nat / Cast skipped-instance parity
example (a : Nat) :
    ((fun x => @observe x (makeBox x)) (operand a)) = a + 1 := by
  dsimp only [operand]
  guard_target =ₛ @observe (a + 1) (makeBox (a + 1)) = a + 1
  rw [observe_value]

example (a : Nat) :
    ((fun x => @observe x (makeBox x)) ((fun k => k + 1) a)) = a + 1 := by
  dsimp only
  guard_target =ₛ @observe (a + 1) (makeBox (a + 1)) = a + 1
  rw [observe_value]

example (a : Nat) :
    (Option.casesOn (some (operand a)) 0 (fun n => @observe n (makeBox n))) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

example (a : Nat) :
    ((fun f => f (operand a)) (fun y => @observe y (makeBox y))) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

def wrapper (n : Nat) := @observe n (makeBox n)

example (a : Nat) : wrapper (operand a) = a + 1 := by
  dsimp only [operand, wrapper]
  rw [observe_value]

example (a : Nat) :
    (match some (operand a) with | some n => @observe n (makeBox n) | none => 0) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

example (a : Nat) :
    (let x := operand a; (fun y => @observe y (makeBox y)) x) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

example (a : Nat) :
    (let f := fun x => @observe x (makeBox x); f (operand a)) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

example (a : Nat) :
    (match Nat.succ (operand a) with | .succ n => @observe n (makeBox n) | .zero => 0) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

example (a : Nat) :
    (match (operand a, 0) with | (n, _) => @observe n (makeBox n)) = a + 1 := by
  dsimp only [operand]
  rw [observe_value]

-- 2. Higher-order BinderInfo / non-const head / rec / proj / Type-carrier bailout parity
def pickFn (b : Bool) : (n : Nat) → BoxInst n → Nat :=
  match b with
  | true => @observe
  | false => @observe

example (a : Nat) :
    (let b := true; pickFn b (operand a) (makeBox (operand a))) = a + 1 := by
  dsimp only [pickFn, operand]
  guard_target =ₛ @observe (a + 1) (makeBox (a + 1)) = a + 1
  rw [observe_value]

def observeAlias : (n : Nat) → BoxInst n → Nat := @observe

example (a : Nat) :
    (let _u := 0; observeAlias (operand a) (makeBox (operand a))) = a + 1 := by
  dsimp only [observeAlias, operand]
  -- Stock `dsimp` unfolds head `observeAlias` -> `@observe` before `getFunInfo`,
  -- so the `[BoxInst _]` arg is skipped here; `dsimpFast` must match stock exactly.
  guard_target =ₛ @observe (a + 1) (makeBox (operand a)) = a + 1
  dsimp (config := { instances := true }) only [operand]
  rw [observe_value]

structure FnHolder where
  f : (n : Nat) → BoxInst n → Nat

example (a : Nat) :
    (let h : FnHolder := ⟨@observe⟩; h.1 (operand a) (makeBox (operand a))) = a + 1 := by
  dsimp only [operand]
  guard_target =ₛ @observe (a + 1) (makeBox (a + 1)) = a + 1
  rw [observe_value]

example (a : Nat) :
    (Nat.rec (motive := fun _ => (n : Nat) → BoxInst n → Nat) @observe (fun _ ih => ih) Nat.zero)
      (operand a) (makeBox (operand a)) = a + 1 := by
  dsimp only [operand]
  guard_target =ₛ @observe (a + 1) (makeBox (a + 1)) = a + 1
  rw [observe_value]

-- 3. Multi-step lazy-let reduction under casesOn & dead-branch avoidance
inductive Tag where | a | b | c

def bigDead (n : Nat) : Nat := n + 100

example (x : Nat) :
    (let v := bigDead x
     match Tag.a with
     | .a => x + 1
     | .b => v + v
     | .c => v * v) = 1 + x := by
  dsimp only [bigDead]
  guard_target =ₛ x + 1 = 1 + x
  omega

example (x : Nat) :
    (let y := some (operand x)
     Option.casesOn y 0 (fun z => let w := z + 1; w)) = 2 + x := by
  dsimp only [operand]
  guard_target =ₛ x + 1 + 1 = 2 + x
  omega

-- 4. Cross-hypothesis dsimproc observation parity (dsimpGoal must not share cache with active simprocs)
def marker (n : Nat) : Nat := n

dsimproc ↓ reportVisit (marker _) := fun e => do
  logInfo m!"visiting {e}"
  return .done e

/--
info: visiting marker n
---
info: visiting marker n
-/
#guard_msgs in
example (n : Nat) (_h₁ _h₂ : marker n = 7) : True := by
  dsimp only [↓ reportVisit] at _h₁ _h₂ ⊢

-- 5. Default & custom dischargers must not suppress legitimate repeat discharge attempts
inductive Cond : Prop where | mk

def gate (n : Nat) : Nat := n
theorem gateA (n : Nat) (_ : Cond) : gate n = n := rfl
theorem gateB (n : Nat) (_ : Cond) : gate n = n := rfl
theorem gateTrueA (n : Nat) (_ : True) : gate n = n := rfl
theorem gateTrueB (n : Nat) (_ : True) : gate n = n := rfl

simproc ↓ seeCond (Cond) := fun _ => do
  logInfo "condition"
  return .continue

set_option linter.unusedSimpArgs false in
/--
info: condition
---
info: condition
-/
#guard_msgs in
example (n : Nat) (h : gate n = 42) : gate n = 42 := by
  simp -failIfUnchanged only [gateA, gateB, ↓ seeCond]
  exact h

#guard_msgs in
run_meta do
  for useIndex in [true, false] do
    let thms ← ({} : SimpTheorems).addConst ``gateTrueA
    let thms ← thms.addConst ``gateTrueB
    let ctx ← Simp.mkContext (config := { index := useIndex }) (simpTheorems := #[thms])
    let calls ← IO.mkRef (0 : Nat)
    let disch : Simp.Discharge := fun p => do
      unless p.isConstOf ``True do throwError "unexpected premise {p}"
      calls.modify (· + 1)
      if (← calls.get) == 2 then return some (mkConst ``True.intro)
      return none
    let methods : Simp.Methods := {
      post := Simp.rewritePost
      discharge? := disch
    }
    let arg := mkNatLit 42
    let input := mkApp (mkConst ``gate) arg
    let (r, _) ← Simp.mainCore input ctx {} methods
    unless (← calls.get) == 2 && r.expr == arg do
      throwError "second discharge suppressed for index={useIndex}: calls={← calls.get} expr={r.expr}"

end DsimpFastSoundness
