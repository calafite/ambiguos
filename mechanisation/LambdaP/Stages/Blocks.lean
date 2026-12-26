/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Definitions
import LambdaP.Full.RealTables

/-!
# tables of total stages

lookups in a signature extended by a definition or by a structural block, the translation of a
block, and the declaration of a checked block as a sequence of definitions.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {P : Program} {names : Nat → Name} {B : Block} {F : Family} {types : Nat → Tm}
  {κ : Closing}

/-- a member of a list at a position occurs in the numbered list. -/
theorem zipIdx_get {α : Type} {xs : List α} {x : α} {i : Nat} (h : (x, i) ∈ xs.zipIdx) :
    xs[i]? = some x := List.mk_mem_zipIdx_iff_getElem?.mp h

/-- names outside a block keep their definitions and their code. -/
theorem Program.addBlock_old (P : Program) (names : Nat → Name) (types : Nat → Tm) {g : Nat}
    (old : ∀ j M, F.members[j]? = some M → g ≠ B.first + j) :
    (P.addBlock names B F types).sig.definitions g = P.sig.definitions g ∧
      (P.addBlock names B F types).bodies g = P.bodies g := by
  unfold Program.addBlock
  apply fold_property (fun Q : Program =>
    Q.sig.definitions g = P.sig.definitions g ∧ Q.bodies g = P.bodies g)
  · rintro q ⟨M, j⟩ mem prev
    have ne := old j M (zipIdx_get mem)
    simpa only [Signature.define, insertAt, ite_eq_right ne] using prev
  · exact .inl ⟨rfl, rfl⟩

/-- a block declares the kernel term and the clauses of each member. -/
theorem Program.addBlock_new (P : Program) (names : Nat → Name) (B : Block) (types : Nat → Tm)
    {j : Nat} {M : Member} (mem : F.members[j]? = some M) :
    (P.addBlock names B F types).sig.definitions (B.first + j) = some (types j, B.kernel j M) ∧
      (P.addBlock names B F types).bodies (B.first + j) =
        Stages.runtimeWith names B P.sig F j M := by
  unfold Program.addBlock
  apply fold_property (fun Q : Program =>
    Q.sig.definitions (B.first + j) = some (types j, B.kernel j M) ∧
    Q.bodies (B.first + j) = Stages.runtimeWith names B P.sig F j M)
  · rintro q ⟨N, k⟩ slot prev
    by_cases eq : j = k
    · subst k
      have same := zipIdx_get slot
      rw [mem] at same
      cases same
      simp [Signature.define, insertAt]
    · have ne : B.first + j ≠ B.first + k := by omega
      simpa only [Signature.define, insertAt, ite_eq_right ne] using prev
  · right
    exact ⟨(M, j), List.mk_mem_zipIdx_iff_getElem?.mpr mem,
      fun q => by simp [Signature.define, insertAt]⟩

/-- a block adds no family and no primitive. -/
theorem Program.addBlock_tables (P : Program) (names : Nat → Name) (B : Block) (F : Family)
    (types : Nat → Tm) : (P.addBlock names B F types).sig.families = P.sig.families ∧
      (P.addBlock names B F types).sig.primitives = P.sig.primitives := by
  unfold Program.addBlock
  apply fold_property (fun Q : Program =>
    Q.sig.families = P.sig.families ∧ Q.sig.primitives = P.sig.primitives)
  · rintro _ ⟨_, _⟩ _ prev; exact prev
  · exact .inl ⟨rfl, rfl⟩

/-- a structural block adds no higher-order primitive. -/
theorem Program.addBlock_operations (P : Program) (names : Nat → Name) (B : Block) (F : Family)
    (types : Nat → Tm) : (P.addBlock names B F types).sig.operations = P.sig.operations := by
  unfold Program.addBlock
  apply fold_property (fun Q : Program => Q.sig.operations = P.sig.operations)
  · rintro _ ⟨_, _⟩ _ prev; exact prev
  · exact .inl rfl

/-- a definition of a signature with a block is old or a member of the block. -/
theorem Program.addBlock_cases (P : Program) (names : Nat → Name) (types : Nat → Tm) {g : Nat} :
    (∃ j M, F.members[j]? = some M ∧ g = B.first + j) ∨
      ((∀ j M, F.members[j]? = some M → g ≠ B.first + j) ∧
        (P.addBlock names B F types).sig.definitions g = P.sig.definitions g) := by
  by_cases h : ∃ j M, F.members[j]? = some M ∧ g = B.first + j
  · exact .inl h
  · have old : ∀ j M, F.members[j]? = some M → g ≠ B.first + j :=
      fun j M m e => h ⟨j, M, m, e⟩
    exact .inr ⟨old, (P.addBlock_old names types old).1⟩

/-- **a checked block is a sequence of definitions.** every member is checked in the common
prefix. -/
theorem Program.addBlock_defines (P : Program) (names : Nat → Name)
    (check : ∀ j M, F.members[j]? = some M → P.sig.definitions (B.first + j) = none ∧
      DefinitionChecked P.sig (types j) (B.kernel j M)) :
    DefinesOver P.sig (P.addBlock names B F types).sig := by
  unfold Program.addBlock
  suffices ∀ (ms : List Member) (i : Nat) (Q : Program), DefinesOver P.sig Q.sig →
      (∀ n M, ms[n]? = some M → F.members[i + n]? = some M) →
      (∀ j, i ≤ j → Q.sig.definitions (B.first + j) = P.sig.definitions (B.first + j)) →
      DefinesOver P.sig ((ms.zipIdx i).foldl (fun R (M, j) =>
        (⟨R.sig.define (B.first + j) (types j) (B.kernel j M),
          fun g => if g = B.first + j then Stages.runtimeWith names B P.sig F j M
            else R.bodies g⟩ : Program)) Q).sig by
    exact this F.members 0 P .refl (by simp) (fun _ _ => rfl)
  intro ms
  induction ms with
  | nil => exact fun _ _ ord _ _ => ord
  | cons M ms rest =>
    intro i Q ord part fresh
    obtain ⟨free, ca, cb, ⟨l, ty⟩, body⟩ := check i M (part 0 M rfl)
    have unused := (fresh i (Nat.le_refl _)).trans free
    rw [List.zipIdx_cons, List.foldl_cons]
    refine rest (i + 1) _ (.define ord unused
      ⟨ca, cb, ⟨l, ty.extend ord.extends⟩, body.extend ord.extends⟩) ?_ ?_
    · intro n N h
      rw [show i + 1 + n = i + (n + 1) by omega]
      exact part (n + 1) N h
    · intro j hj
      simp only [Signature.define, insertAt,
        ite_eq_right (show B.first + j ≠ B.first + i by omega)]
      exact fresh j (by omega)

/-- with the total names the clauses are those of the pure target. -/
theorem runtimeWith_total (B : Block) (S : Signature) (F : Family) (j : Nat) (M : Member) :
    Stages.runtimeWith totalName B S F j M = B.runtime S F j M := rfl

/-- with the total names a block is a block of the pure target. -/
theorem Program.addBlock_total (P : Program) (B : Block) (F : Family) (types : Nat → Tm) :
    P.addBlock totalName B F types = P.block B F types := rfl

/-- a structural block with every term translated. -/
def Block.close (κ : Closing) (B : Block) : Block :=
  ⟨B.first, B.family, closeTele κ B.fixed, B.params.close κ, B.motives.close κ,
    B.methods.close κ⟩

/-- the type part of an entry list under a mark, translated. -/
theorem closeTele_map (κ : Closing) (k : Bool) (ts : List Tm) (h : ∀ t ∈ ts, Fixed κ t) :
    closeTele κ (ts.map fun t => (k, t)) = ts.map fun t => (k, t) := by
  refine Fixed.tele fun d m => ?_
  simp only [List.mem_map] at m
  obtain ⟨t, mt, rfl⟩ := m
  exact h t mt

/-- **translation commutes with the recursor term of a block.** -/
theorem Block.kernel_close (c : κ.Closed) (B : Block) (j : Nat) {M : Member} (h : M.Fixed κ)
    (spine : B.params.IsSpine) : (B.kernel j M).close κ = (B.close κ).kernel j M := by
  unfold Block.kernel
  simp only [Block.close]
  have types : ∀ d ∈ M.indices.map (fun t => (false, t)), Fixed κ d.2 := by
    intro d m
    simp only [List.mem_map] at m
    obtain ⟨t, mt, rfl⟩ := m
    exact h.indices t mt
  rw [lams_close, lams_close, closeTele_subst c _ _ types, spineSub_close _ spine, blank_close]
  simp only [Tm.close, Tm.close_rename c, varSpine_close]

/-- a renamed term is a list only when the term is. -/
theorem Tm.IsSpine.of_rename {s : Tm} {r : Ren} (h : (s.rename r).IsSpine) : s.IsSpine := by
  induction s with
  | nil => trivial
  | cons a t _ ih => exact ih h
  | _ => exact h.elim

/-- the argument lists inside abstractions are lists. -/
theorem uses_lams {N I : Nat → Prop} {tele : List (Bool × Tm)} {b : Tm}
    (h : (lams tele b).Uses N I) : b.Uses N I := by
  induction tele with
  | nil => exact h
  | cons d rest ih => exact ih h.2

/-- the parameters of a block whose recursor term is typed form a list. -/
theorem Block.params_spine {B : Block} {j : Nat} {M : Member} {N I : Nat → Prop}
    (h : (B.kernel j M).Uses N I) : B.params.IsSpine := by
  unfold Block.kernel at h
  exact (uses_lams (uses_lams h)).2.1.1.of_rename

end LambdaP.Full
