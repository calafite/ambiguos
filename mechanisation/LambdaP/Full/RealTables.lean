/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealBlock

/-!
# the two global tables of a checked block
-/

namespace LambdaP.Full

variable {P Q : Program} {B : Block} {F : Family} {types : Nat → Tm}
  {g j : Nat} {M : Member} {R : Runtime}

/-- a property preserved by the updates, either initially true or established
by one of them, holds of the final table. -/
theorem fold_property {α β : Type} {update : β → α → β} {xs : List α} {init : β}
    (good : β → Prop)
    (preserve : ∀ q x, x ∈ xs → good q → good (update q x))
    (start : good init ∨ ∃ x ∈ xs, ∀ q, good (update q x)) :
    good (xs.foldl update init) := by
  induction xs generalizing init with
  | nil => simpa using start
  | cons y ys ih =>
    apply ih (init := update init y) (fun q x h => preserve q x (List.mem_cons_of_mem _ h))
    rcases start with h | ⟨x, mem, set⟩
    · exact .inl (preserve init y (List.mem_cons_self ..) h)
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact .inl (set init)
      · exact .inr ⟨x, tail, set⟩

/-- names outside the new block retain both their bodies and their declarations. -/
theorem Program.block_old (P : Program) (types : Nat → Tm)
    (old : ∀ j M, F.members[j]? = some M → g ≠ B.first + j) :
    (P.block B F types).sig.definitions g = P.sig.definitions g ∧
      (P.block B F types).bodies g = P.bodies g := by
  unfold Program.block
  apply fold_property (fun Q : Program => Q.sig.definitions g = P.sig.definitions g ∧ Q.bodies g = P.bodies g)
  · rintro q ⟨M, j⟩ mem prev
    have ne := old j M (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    simpa only [Signature.define, insertAt, ite_eq_right ne] using prev
  · exact .inl ⟨rfl, rfl⟩

/-- the block installs both bodies at the same index. -/
theorem Program.block_new (P : Program) (B : Block) (types : Nat → Tm)
    (mem : F.members[j]? = some M) :
    (P.block B F types).sig.definitions (B.first + j) = some (types j, B.kernel j M) ∧
      (P.block B F types).bodies (B.first + j) = B.runtime P.sig F j M := by
  unfold Program.block
  apply fold_property (fun Q : Program =>
    Q.sig.definitions (B.first + j) = some (types j, B.kernel j M) ∧
    Q.bodies (B.first + j) = B.runtime P.sig F j M)
  · rintro q ⟨N, k⟩ slot prev
    by_cases eq : j = k
    · subst k
      have same := List.mk_mem_zipIdx_iff_getElem?.mp slot
      rw [mem] at same
      cases same
      simp [Signature.define, insertAt]
    · have ne : B.first + j ≠ B.first + k := by omega
      simpa only [Signature.define, insertAt, ite_eq_right ne] using prev
  · right
    exact ⟨(M, j), List.mk_mem_zipIdx_iff_getElem?.mpr mem,
      fun q => by simp [Signature.define, insertAt]⟩

/-- a checked block preserves all earlier definitions and bodies. -/
theorem Block.Checked.old {d} (checked : B.Checked P.sig F types)
    (found : P.sig.definitions g = some d) :
    (P.block B F types).sig.definitions g = some d ∧
      (P.block B F types).bodies g = P.bodies g := by
  have old : ∀ j M, F.members[j]? = some M → g ≠ B.first + j := by
    intro j M mem eq
    rw [eq, (checked.2 j M mem).1] at found
    cases found
  obtain ⟨a, b⟩ := P.block_old types old
  exact ⟨a.trans found, b⟩

/-- a block adds no higher-order primitive. -/
theorem Program.block_operations (P : Program) (B : Block) (F : Family) (types : Nat → Tm) :
    (P.block B F types).sig.operations = P.sig.operations := by
  unfold Program.block
  apply fold_property (fun Q : Program => Q.sig.operations = P.sig.operations)
  · rintro _ ⟨_, _⟩ _ prev; exact prev
  · exact .inl rfl

/-- the two signatures on either side of a checked block are ordered by inclusion. -/
theorem Extends.block (checked : B.Checked P.sig F types) :
    Extends P.sig (P.block B F types).sig := by
  have same : (P.block B F types).sig.families = P.sig.families ∧
      (P.block B F types).sig.primitives = P.sig.primitives := by
    unfold Program.block
    apply fold_property (fun Q : Program => Q.sig.families = P.sig.families ∧ Q.sig.primitives = P.sig.primitives)
    · rintro _ ⟨_, _⟩ _ prev; exact prev
    · exact .inl ⟨rfl, rfl⟩
  exact ⟨fun h => by rw [same.1]; exact h, fun h => by rw [same.2]; exact h,
    fun h => (checked.old h).1, fun h => by rw [P.block_operations B F types]; exact h⟩

/-- agreement with the runtime at just the names already declared. -/
def Program.Matches (P : Program) (R : Runtime) : Prop :=
  ∀ {g d}, P.sig.definitions g = some d → R.globals (totalName g) = P.bodies g

/-- the final runtime supplies the whole simultaneous block. -/
theorem Program.Matches.loaded (h : (P.block B F types).Matches R)
    (check : B.Checked P.sig F types) : B.Loaded P.sig R F := by
  intro j M mem
  have both := P.block_new B types mem
  exact ⟨(h both.1).trans both.2, (check.2 j M mem).2.2.2⟩

end LambdaP.Full
