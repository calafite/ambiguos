/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.InterpLaws
import LambdaP.Full.Presupposition

/-!
# related closed terms

the meaning of a type is unique even when the derivations use different
universe levels. a relation at a universe can be decoded at its exact level.
-/

namespace LambdaP.Full

/-- two closed terms related at an interpreted type. -/
def Related (S : Signature) (R : Runtime) (A x y : Tm) : Prop :=
  ∃ i T, Meaning S R i A T ∧ El S T A x y

/-- the syntactic part of the relation. -/
structure CheckedPair (S : Signature) (A x y : Tm) : Prop where
  left : Typed S x A
  right : Typed S y A
  equal : Equal S x y A

variable {S : Signature} {R : Runtime} {A B x y z : Tm} {i j : Nat} {T : Sem}

/-- reflexive typed reduction. -/
theorem Reduces.refl (d : Typed S x A) : Reduces S x x A :=
  ⟨.refl _, d, .reflexive d⟩

/-- a typed equality is enough for the syntactic part. -/
theorem CheckedPair.ofEq (sig : Ordered S) (eq : Equal S x y A) : CheckedPair S A x y :=
  ⟨(eq.endpoints sig .nil).1, (eq.endpoints sig .nil).2.1, eq⟩

/-- a related pair has both typings and their equality. -/
theorem Related.checked (h : Related S R A x y) : CheckedPair S A x y := by
  obtain ⟨_, _, _, a, b, e, _⟩ := h
  exact ⟨a, b, e⟩

/-- add the semantic test at an interpretation of the type. -/
theorem CheckedPair.related (h : CheckedPair S A x y) (m : Meaning S R i A T)
    (test : T.rel x y) : Related S R A x y :=
  ⟨_, _, m, h.left, h.right, h.equal, test⟩

/-- read a related pair at any interpretation of its type. -/
theorem Related.atMeaning (h : Related S R A x y) (m : Meaning S R i A T) : El S T A x y := by
  obtain ⟨_, _, other, e⟩ := h
  cases other.unique m
  exact e

/-- symmetry at a closed type. -/
theorem Related.symm (h : Related S R A x y) : Related S R A y x := by
  obtain ⟨_, _, m, e⟩ := h
  exact ⟨_, _, m, m.per.flip e⟩

/-- transitivity at a closed type. -/
theorem Related.trans (h : Related S R A x y) (k : Related S R A y z) : Related S R A x z := by
  obtain ⟨_, _, m, e⟩ := h
  exact ⟨_, _, m, m.per.chain e (k.atMeaning m)⟩

/-- the left term is related to itself. -/
theorem Related.left (h : Related S R A x y) : Related S R A x x := h.trans h.symm

/-- the right term is related to itself. -/
theorem Related.right (h : Related S R A x y) : Related S R A y y := h.symm.left

/-- expansion along a typed reduction of the first term. -/
theorem Related.expand (h : Related S R A y z) (ty : Typed S x A) (r : Reduces S x y A) :
    Related S R A x z := by
  obtain ⟨_, _, m, e⟩ := h
  exact ⟨_, _, m, m.per.head ty r e⟩

/-- expansion on both sides, with a common type. -/
theorem Related.expandBoth {x' y'} (h : Related S R A x' y') (pair : CheckedPair S A x y)
    (a : Reduces S x x' A) (b : Reduces S y y' A) : Related S R A x y :=
  ((h.expand pair.left a).symm.expand pair.right b).symm

/-- the universe at the indicated level always has an interpretation. -/
theorem sort_meaning (S : Signature) (R : Runtime) (i : Nat) :
    Meaning S R (i + 1) (.sort i) (universeSem S R i) :=
  .sort (.refl .sort)

/-- the literal type is interpreted independently of the signature. -/
theorem lit_meaning (S : Signature) (R : Runtime) :
    Meaning S R 0 .litTy (litSem S) := .litTy (.refl .litTy)

/-- decoding at a universe yields one interpretation at the specified level. -/
theorem Related.decode (h : Related S R (.sort i) A B) :
    ∃ T, Meaning S R i A T ∧ Meaning S R i B T :=
  universe_rel.mp (h.atMeaning (sort_meaning _ _ _)).2.2.2

/-- introduction at a universe. -/
theorem CheckedPair.types (h : CheckedPair S (.sort i) A B)
    (a : Meaning S R i A T) (b : Meaning S R i B T) : Related S R (.sort i) A B :=
  h.related (sort_meaning _ _ _) (universe_rel.mpr ⟨T, a, b⟩)

/-- conversion along related types. -/
theorem Related.convert (h : Related S R A x y) (types : Related S R (.sort i) A B) :
    Related S R B x y := by
  obtain ⟨_, a, b⟩ := types.decode
  exact ⟨_, _, b, (h.atMeaning a).convert types.checked.equal⟩

/-- the empty type has no related inhabitants. -/
theorem Related.absurd (h : Related S R .void x y) : False :=
  (h.atMeaning (i := 0) (T := voidSem) (.void (.refl .void))).2.2.2

/-- choose a meaning for each type that has one. -/
noncomputable def meaningOf (S : Signature) (R : Runtime) (A : Tm) : Sem := by
  classical
  exact if h : ∃ T, ∃ i, Meaning S R i A T then h.choose else voidSem

/-- the choice agrees with every interpretation at every level. -/
theorem Interp.chosen (m : Meaning S R i A T) : meaningOf S R A = T := by
  unfold meaningOf
  have e : ∃ T, ∃ i, Meaning S R i A T := ⟨_, _, m⟩
  rw [dite_eq_left e]
  obtain ⟨_, d⟩ := e.choose_spec
  exact d.unique m

/-- the choice can be used without exposing a level. -/
theorem Related.chosen (h : Related S R A x y) : El S (meaningOf S R A) A x y := by
  obtain ⟨_, _, m, e⟩ := h
  rw [m.chosen]
  exact e

end LambdaP.Full
