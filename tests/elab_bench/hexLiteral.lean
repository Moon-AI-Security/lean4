import Lean

/-! Exercise elaboration of large hexadecimal literals without checking in generated source. -/

set_option Elab.async false

open Lean Elab Command

#eval show CommandElabM Unit from do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let count := if bench then 112 else 2
  let digits := if bench then 8192 else 31
  let suffix := String.ofList (List.replicate (digits - 2) 'f')
  for i in [0:count] do
    let name := mkIdent (Name.mkSimple s!"word{i}")
    let hex := Nat.toDigits 16 (i + 16)
    let lit := Syntax.mkNumLit ("0x" ++ String.ofList hex ++ suffix)
    elabCommand (← `(def $name:ident : Nat := $lit:num))
