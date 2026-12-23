/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-23
-/

import LambdaP.Run

/-!
# the runs of the cyclic run fact

the computational half of the paper's proposition on cyclic run facts, on
erased code. with one orientation of the transport the proof field drops the
projection which reenters the block, and the run inside the block succeeds.
with the other orientation the proof field evaluates that projection, and the
block has no successful run at all.

the typed half, that the first block yields a closed term of the empty type,
is in `Stages/Cyclic.lean`.
-/

namespace LambdaP.Cycle

/-- the erased boolean true. -/
def yes : Expr := .con 1 .nil

/-- the first projection of the pair of a boolean and a proof. -/
def first : Expr := .lam (.case (.var 0) (.alt 0 (.var 0) .noalt))

/-- the second projection. -/
def second : Expr := .lam (.case (.var 0) (.alt 0 (.var 1) .noalt))

/-- the body whose transport erases the projection of the proof: only the
symmetry of the inner run, itself a transport, remains. -/
def droppedBody : Expr := .con 0 (.pair yes (.pair (.jay (.jay .unit)) .nil))

/-- the body whose transport keeps the projection of the proof. -/
def keptBody : Expr :=
  .con 0 (.pair yes (.pair (.jay (.app (.glob (.total 1)) (.glob (.part 0)))) .nil))

/-- the runtime with the two projections and one partial constant. -/
def runtime (body : Expr) : Runtime where
  globals name :=
    if name = .part 0 then some body
    else if name = .total 0 then some first
    else if name = .total 1 then some second
    else none
  delta _ _ := none
  higher _ := .trap

/-- the inner run of the accepted program: it unfolds the constant once,
builds the constructor without reentering it, and returns true. -/
theorem dropped_runs :
    ∃ steps, Eval (runtime droppedBody) .nil (.app (.glob (.total 0)) (.glob (.part 0)))
      steps 1 (.con 1 .nil) := by
  have computed : eval (runtime droppedBody) 20 .nil (.app (.glob (.total 0)) (.glob (.part 0)))
      = some (.con 1 .nil, 6, 1) := by decide
  exact ⟨6, eval_sound _ _ _ _ _ _ _ computed⟩

/-- with the projection kept, evaluating the constant evaluates the constant
again, so it has no successful run of any length. -/
theorem kept_diverges (env : Val) (steps unfoldings : Nat) (value : Val) :
    ¬ Eval (runtime keptBody) env (.glob (.part 0)) steps unfoldings value := by
  induction steps using Nat.strongRecOn generalizing env unfoldings value with
  | ind steps shorter =>
      intro ran
      cases ran with
      | glob found ranBody =>
          have body : (runtime keptBody).globals (.part 0) = some keptBody := rfl
          rw [body] at found
          cases found
          cases ranBody with
          | con ranFields =>
              cases ranFields with
              | pair _ ranProof =>
                  cases ranProof with
                  | pair ranTransport _ =>
                      cases ranTransport with
                      | jay ranBase =>
                          cases ranBase with
                          | app _ ranArgument _ =>
                              exact shorter _ (by omega) _ _ _ ranArgument

end LambdaP.Cycle
