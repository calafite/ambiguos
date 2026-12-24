/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import LeanTheory

/-!
# the axioms of the whole development

the build fails if any declaration of a module of this package uses an axiom besides `propext`,
`Classical.choice` and `Quot.sound`. Lean4Lean has unfinished theorems, and a use of one of them
appears here as `sorryAx`.
-/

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
