/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import LeanTheory

/-!
# checks on the whole development

the first check compares the types of the explicit constants with the constants of the same name in
the running Lean. a mistake in one of them would leave the theorems true, but about other constants.

the second check is about axioms. the build fails if any declaration of a module of this package uses an axiom besides `propext`,
`Classical.choice` and `Quot.sound`. Lean4Lean has unfinished theorems, and a use of one of them
appears here as `sorryAx`.
-/

set_option autoImplicit false

open Lean4Lean (VLevel VExpr)

/-- a level is the translation of a level of Lean with the given parameter names. -/
def levelAgrees (params : List Lean.Name) : VLevel → Lean.Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelAgrees params a b
  | .max a a', .max b b' | .imax a a', .imax b b' =>
    levelAgrees params a b && levelAgrees params a' b'
  | .param i, .param n => params[i]? == some n
  | _, _ => false

/-- an expression is the translation of an expression of Lean, up to the names and kinds of
binders. -/
def agrees (params : List Lean.Name) : VExpr → Lean.Expr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort l => levelAgrees params u l
  | .const c us, .const n ls =>
    c == n && us.length == ls.length && (us.zip ls).all fun (u, l) => levelAgrees params u l
  | .app f a, .app g b => agrees params f g && agrees params a b
  | .lam A b, .lam _ A' b' _ | .forallE A b, .forallE _ A' b' _ =>
    agrees params A A' && agrees params b b'
  | _, _ => false

open Lean in
run_cmd do
  let constants := LeanTheory.booleanConstants ++ LeanTheory.choiceConstants
  for c in constants do
    let info ← getConstInfo c.name
    unless info.levelParams.length == c.uvars && agrees info.levelParams c.type info.type do
      throwError "the type of {c.name} is not its type in Lean"
  logInfo m!"compared {constants.length} constants with Lean"

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`LeanTheory).isPrefixOf module do continue
    for name in data.constNames do
      checked := checked + 1
      let extra := (← collectAxioms name).filter
        (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
      unless extra.isEmpty do bad := bad.push (name, extra)
  if checked == 0 then throwError "no declaration was checked"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"checked {checked} declarations; no other axiom"
