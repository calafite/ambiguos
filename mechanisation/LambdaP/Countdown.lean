/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Derivation

/-!
# one partial program, end to end

a partial function which counts down to true, with a witness which returns
false. its unrollings are derivable at every depth, so the fundamental theorem
applies to a recorded run with no remaining hypothesis.
-/

namespace LambdaP.Countdown

open SemType

/-- true at zero, otherwise the function itself at the predecessor. -/
def body : Expr :=
  .lam (.case (.var 0)
    (.alt 0 (.con 1 .nil) (.alt 1 (.app (.glob (.part 0)) (.var 0)) .noalt)))

/-- the signature of the one partial function. -/
def program : Program where
  totals _ := none
  bodies p := if p = 0 then some body else none
  witnesses p := if p = 0 then some (.lam (.con 0 .nil)) else none
  block _ := 0
  delta _ _ := none
  higher _ := .trap

/-- the denotation of the unrolling at each depth. -/
def approximant : Nat → Nat → Bool
  | 0 => fun _ => false
  | depth + 1 => fun n =>
      Nat.rec (motive := fun _ => Bool) true (fun m _ => approximant depth m) n

/-- every unrolled global up to the presented depth is derivable. -/
theorem derived (k : Nat) :
    ∀ j, j ≤ k → ∀ Γ : Context,
      Derives (program.target k false) Γ (fun _ => pi (program.target k false) nat fun _ => bool)
        (.glob (.aux 0 j)) (fun _ => approximant j) := by
  intro j
  induction j with
  | zero =>
      intro _ Γ
      refine .global (body := .lam (.con 0 .nil)) rfl ?_
      exact .lam (A := fun _ => nat) (B := fun _ _ => bool) (f := fun _ _ => false) (.truth false)
  | succ j ih =>
      intro bound Γ
      refine .global (body := .lam (.case (.var 0)
        (.alt 0 (.con 1 .nil) (.alt 1 (.app (.glob (.aux 0 j)) (.var 0)) .noalt)))) ?_ ?_
      · change (if j + 1 ≤ k then _ else none) = _
        rw [ite_eq_left bound]
        rfl
      · refine .lam (A := fun _ => nat) (B := fun _ _ => bool)
          (f := fun _ => approximant (j + 1)) ?_
        refine .natCase (Γ := Context.keep _ fun _ => nat) (C := fun _ _ => bool)
          (n := fun p => p.2) (x := fun _ => true) (y := fun _ m => approximant j m)
          (.var .here) (.truth true) ?_
        exact .app (A := fun _ => nat) (B := fun _ _ => bool) (ih (by omega) _) (.var .here)

/-- the recorded test: the function at two. -/
def test : Expr := .app (.glob (.part 0)) (.con 1 (.pair (.con 1 (.pair (.con 0 .nil) .nil)) .nil))

/-- its run returns true with three partial unfoldings. -/
theorem test_runs : ∃ steps, Eval program.source .nil test steps 3 (.con 1 .nil) := by
  have computed : (eval program.source 30 .nil test).map (fun r => (r.1, r.2.2))
      = some (.con 1 .nil, 3) := by decide
  obtain ⟨⟨value, steps, unfoldings⟩, ran, same⟩ := Option.map_eq_some_iff.mp computed
  cases same
  exact ⟨steps, eval_sound _ _ _ _ _ _ _ ran⟩

/-- **the run fact holds of every unrolling of depth at least three.** -/
theorem test_holds : ∀ k, 3 ≤ k → approximant k 2 = true := by
  have formed : program.WellFormed :=
    ⟨fun _ _ _ found => (nomatch found), fun _ => trivial⟩
  obtain ⟨_, ran⟩ := test_runs
  refine run_fact_derived formed (t := fun k => approximant k 2) (fun k => ?_) ran
  exact .app (A := fun _ => nat) (B := fun _ _ => bool) (derived k k (Nat.le_refl k) _)
    (.succ (.succ .zero))

/-- the bound is exact: depth two gives false. -/
theorem too_shallow : approximant 2 2 = false := by decide

end LambdaP.Countdown
