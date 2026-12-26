/-
author: Walter Linhares
created: 2026-12-26
modified: 2026-12-26
-/

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import LambdaP

/-!
# audit of the calculus development

the build rejects any declaration in a `LambdaP` module which depends on an axiom outside the
three standard axioms. the certificate test library is intentionally not imported here.
-/

set_option autoImplicit false

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`LambdaP).isPrefixOf module do continue
    for name in data.constNames do
      checked := checked + 1
      let extra := (← collectAxioms name).filter
        (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
      unless extra.isEmpty do bad := bad.push (name, extra)
  if checked == 0 then throwError "no declaration was checked"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"checked {checked} declarations; no other axiom"
