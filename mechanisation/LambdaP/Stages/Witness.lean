/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Unrolling
import LambdaP.Full.LiteralPure
import LambdaP.Full.TablePure

/-!
# interpretation by witnesses, and typing of unrollings

the two lemmas of the paper on finite unrolling, for signatures without run facts, and the step
from an interpretation to conservativity. consistency of the source signature needs consistency of
the pure base alone, because the definitions of the target can be eliminated.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {κ κ' : Closing}

/-- two closings, one after the other. -/
def Closing.after (κ κ' : Closing) : Closing :=
  ⟨fun g => (κ.name g).close κ', fun i => (κ.fact i).close κ'⟩

/-- translating twice is translating once. -/
theorem Tm.close_close (t : Tm) : (t.close κ).close κ' = t.close (κ.after κ') := by
  induction t <;> simp only [Tm.close, *] <;> rfl

namespace Stages

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {B : Base} {r : Stages}
  {M : List Partial} {depth : Nat → Nat}

/-- a signature without run facts. -/
def NoFacts (r : Stages) : Prop :=
  ∀ {i earlier b budget}, ¬ HasFact r i earlier b budget

/-- without run facts there is nothing to justify. -/
theorem NoFacts.justified (h : NoFacts r) : Justified B depth r := fun f => (h f).elim

/-- the closing which acts on the placeholders of one block and keeps the other names. -/
def placeholders (M : List Partial) (u : Nat → Tm) : Closing :=
  ⟨fun g => if (member M g).isSome then u g else .const g, fun _ => reflTrue⟩

/-- **the defining equation of the unrolling**, as in the paper: the interpretation of the prefix
acts first and leaves the placeholders of the block, and then the placeholders are replaced by the
unrollings at the previous depth. the condition says that the interpretation of the prefix mentions
no placeholder. -/
theorem unroll_succ {j p : Nat} {d : Partial} (here : member M p = some d)
    (clear : ∀ g, member M g = none →
      Fixed (placeholders M (unroll κ M j)) (κ.name g))
    (facts : ∀ i, Fixed (placeholders M (unroll κ M j)) (κ.fact i)) :
    unroll κ M (j + 1) p =
      (d.body.close (κ.extend M .const)).close (placeholders M (unroll κ M j)) := by
  simp only [unroll, here, Option.map_some, Option.getD_some]
  rw [Tm.close_close]
  congr 1
  simp only [Closing.extend, Closing.after, Closing.mk.injEq]
  constructor
  · funext g
    cases e : member M g with
    | none => simpa using (clear g e).symm
    | some d => simp [Tm.close, placeholders, e]
  · funext i
    exact (facts i).symm

/-- **typing of unrollings at any depth**, for a signature without run facts: every choice of
block depths gives a translation into the base extended by definitions, which preserves typing and
conversion. -/
theorem typing_any_depth (h : WellFormed (stratified run) B r) (none : NoFacts r)
    (depth : Nat → Nat) : DefinesOver B.program.sig (target B depth r).sig ∧
      ∀ {Γ J}, Judge (stratified run) B r Γ J →
        Judg (target B depth r).sig (closeCtx (unrolling depth r) Γ)
          (J.close (unrolling depth r)) :=
  have u := h.unrolled (depth := depth) none.justified
  ⟨u.defines, fun d => u.translates.judg d⟩

/-- the interpretation by witnesses. -/
abbrev byWitnesses : Stages → Closing := unrolling fun _ => 0

/-- at depth zero a constant becomes its translated witness. -/
theorem byWitnesses_name {p : Nat} {d : Partial} (here : member M p = some d) :
    (byWitnesses (.partials M :: r)).name p = d.witness.close (byWitnesses r) := by
  simp only [byWitnesses, unrolling, Closing.extend, here, Option.isSome_some, ite_true, unroll,
    Option.map_some, Option.getD_some]

/-- **interpretation by witnesses.** substituting the witnesses in stage order is a pure
translation which preserves typing and conversion. -/
theorem witness_translation (h : WellFormed (stratified run) B r) (none : NoFacts r) :
    DefinesOver B.program.sig (target B (fun _ => 0) r).sig ∧
      ∀ {Γ J}, Judge (stratified run) B r Γ J →
        Judg (target B (fun _ => 0) r).sig (closeCtx (byWitnesses r) Γ) (J.close (byWitnesses r)) :=
  typing_any_depth h none _

/-- **an interpretation by unrolling gives conservativity.** the translation fixes the types of the
base, and the definitions of the target are eliminated. -/
theorem Unrolled.conservative (u : Unrolled run B depth r)
    (h : WellFormed (stratified run) B r) : Conservative (stratified run) B r := by
  rintro A ⟨i, type⟩ ⟨t, d⟩
  have out := u.translates.judg d
  simp only [Form.close] at out
  rw [show A.close _ = A from type.fixed (h.keeps depth)] at out
  exact u.defines.conservative h.formed.pure.ordered ⟨i, type⟩ out

/-- a signature conservative over a consistent base is consistent. -/
theorem Conservative.consistent {K : Calculus} (h : Conservative K B r)
    (kernel : ∀ t, ¬ Judg B.program.sig [] (.typed t .void)) (t : Tm) :
    ¬ Judge K B r [] (.typed t .void) := by
  intro d
  obtain ⟨u, du⟩ := h .void ⟨0, .void⟩ ⟨t, d⟩
  exact kernel u du

/-- **consistency without run facts**: the last sentence of the lemma on witnesses. the hypothesis
is the kernel part of the theorem on the pure target at the base. -/
theorem witness_consistent (h : WellFormed (stratified run) B r) (none : NoFacts r)
    (kernel : PureKernel B.program.sig) (t : Tm) :
    ¬ Judge (stratified run) B r [] (.typed t .void) :=
  ((h.unrolled (depth := fun _ => 0) none.justified).conservative h).consistent
    (fun _ d => kernel.consistent d) t

/-- the bases for which the theorem on the pure target is proved: tables on literals or no tables,
no indexed family, or every table declared before every indexed family. -/
inductive Covered (S : Signature) : Prop where
  | literal : LiteralTables S → Covered S
  | unindexed : Unindexed S → Covered S
  | early {b : Bool} : Early S b → Covered S

/-- definitions keep a signature in the covered class. -/
theorem Covered.define {S T : Signature} (h : Covered S) (d : DefinesOver S T) : Covered T := by
  cases h with
  | literal h =>
    refine .literal fun {o p} found => h (o := o) (p := p) ?_
    rw [← d.tables.2]; exact found
  | unindexed h =>
    refine .unindexed fun {f F} found => h (f := f) (F := F) ?_
    rw [← d.tables.1]; exact found
  | @early b h =>
    refine .early (b := b) ?_
    induction d with
    | refl => exact h
    | define _ fresh check ih => exact .define ih fresh check

/-- **the theorem on the pure target holds for every program over a covered signature.** -/
theorem Covered.pure {P : Program} (h : Covered P.sig) (pure : Pure P) (R : Runtime) :
    PureTheorem P R := by
  cases h with
  | literal h => exact pure.pure h R
  | unindexed h => exact pure.pure_unindexed h R
  | early h => exact pure.pure_early h R

end Stages

end LambdaP.Full
