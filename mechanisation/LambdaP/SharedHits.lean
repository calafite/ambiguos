/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-25
-/

import LambdaP.Simulation
import LambdaP.Run

/-!
# counting the references of a sharing run does not bound the depth

a block of two partial constants: the first is the second, and the second
tests for zero and calls the first. a sharing run of the first constant at one
references the block three times, the hit included, but the unshared run
unfolds it four times and depth three gives the wrong answer.

this file has the untyped runs. the typed signature, the count of references as
a definition and the refutation at depth three are in `Stages/References.lean`.
-/

namespace LambdaP.SharedHits

/-- the first partial constant. -/
def first : Expr := .glob (.part 0)

/-- the body of the first constant is an alias of the second. -/
def aliasBody : Expr := .glob (.part 1)

/-- true at zero, otherwise the first constant at the predecessor. -/
def testBody : Expr :=
  .lam (.case (.var 0) (.alt 0 (.con 1 .nil) (.alt 1 (.app first (.var 0)) .noalt)))

/-- the block of the two constants, both witnessed by the constant false
function. -/
def program : Program where
  totals _ := none
  bodies p := if p = 0 then some aliasBody else if p = 1 then some testBody else none
  witnesses _ := some (.lam (.con 0 .nil))
  block _ := 0
  delta _ _ := none
  higher _ := .trap

/-- the first constant applied to the numeral one. -/
def test : Expr := .app first (.con 1 (.pair (.con 0 .nil) .nil))

/-- the test run over the unrolling of one depth. -/
def atDepth (k : Nat) : Option (Val × Nat × Nat) :=
  eval (program.target k false) 30 .nil (test.unroll fun _ => k)

/-- the sharing run succeeds and computes each of the two globals once. -/
theorem shared_run :
    ((seval program.source 30 (fun _ => none) .nil test).map fun (value, _, count) =>
      (value, count)) = some (.con 1 .nil, 2) := by decide

/-- the unshared run unfolds the block four times. -/
theorem unshared_run :
    eval program.source 30 .nil test = some (.con 1 .nil, 8, 4) := by decide

/-- depth three, which is the number of references of the sharing run, gives
false. -/
theorem too_shallow : atDepth 3 = some (.con 0 .nil, 7, 0) := by decide

/-- depth four gives true. -/
theorem deep_enough : atDepth 4 = some (.con 1 .nil, 8, 0) := by decide

end LambdaP.SharedHits
