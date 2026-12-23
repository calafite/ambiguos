/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Adequacy
import LambdaP.Stages.Example

/-!
# the theorems at the example signature

the signature of `Example.lean` has two partial blocks and two run facts, and the second run uses
the first fact. it meets every hypothesis of the theorem on conservativity at depth two. at depth
zero the first fact is not justified, because the witness of `answer` is `False`.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.Example

open LambdaP.Full.PlainExamples

/-- the base has no table, so the theorem on the pure target is proved for it. -/
theorem covered : Covered base.program.sig :=
  .literal (NoPrimitives.literal fun _ => rfl)

/-- **the example is conservative over the booleans.** -/
theorem stages_conservative : Conservative strict base stages :=
  conservative stages_formed covered

/-- **the example is consistent.** -/
theorem stages_consistent (t : Tm) : ¬ Judge strict base stages [] (.typed t .void) :=
  consistent stages_formed covered t

/-- every recorded run has at most two partial unfoldings. -/
theorem unfoldings_bound {i : Nat} {earlier : Stages} {b : Tm} {budget steps unfoldings : Nat}
    (f : HasFact stages i earlier b budget)
    (h : Succeeds strict base earlier b budget steps unfoldings) : unfoldings ≤ 2 := by
  obtain ⟨e, code, run, _⟩ := h
  have test : unfoldings ≤ 2 ∨ HasFact second i earlier b budget := by
    cases f with
    | here =>
      obtain ⟨e', code', run', _⟩ := test_runs
      rw [code] at code'
      cases code'
      exact .inl (Nat.le_of_eq (Eval.deterministic run run').2.1)
    | there f => exact .inr f
  rcases test with small | f
  · exact small
  cases f with
  | there f => cases f with
    | there f => cases f with
      | here =>
        obtain ⟨e', code', run', _⟩ := answer_runs
        rw [code] at code'
        cases code'
        exact Nat.le_trans (Nat.le_of_eq (Eval.deterministic run run').2.1) (by decide)
      | there f => cases f with
        | there f => cases f

/-- **the interpretation at depth two** preserves typing and conversion, with every hypothesis of
the theorem on conservativity met by a signature with nested run facts. -/
theorem depth_two {Γ : Ctx} {J : Form} (d : Judge strict base stages Γ J) :
    Judg (uniformTarget base 2 stages).sig (closeCtx (uniform 2 stages) Γ)
      (J.close (uniform 2 stages)) :=
  (conservativity stages_formed (formed.pureTheorem covered) unfoldings_bound).2.1 d

/-- **the interpretation with witnesses does not justify the run facts**: at depth zero the constant
`answer` is `False`, and the first fact says that it is `True`. -/
theorem depth_zero : ¬ Justified base (fun _ => 0) stages := by
  intro just
  have wrong : Judg base.program.sig [] (.equal falsity truth boolType) :=
    just (.there (.there (.there .here)))
  exact absurd ((formed.pureTheorem covered _ .base).kernel.disjoint wrong) (by decide)

end LambdaP.Full.Stages.Example
