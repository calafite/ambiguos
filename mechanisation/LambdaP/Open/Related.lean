/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Layered

/-!
# related closed terms

the meaning of a type is unique even when the derivations use different
universe levels. a relation at a universe can be decoded at its exact level.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

/-- two closed terms related at an interpreted type. -/
def Related (S : Signature) (A x y : Tm) : Prop :=
  ∃ i T, Meaning S i A T ∧ El S T A x y

/-- the syntactic part of the relation. -/
structure CheckedPair (S : Signature) (A x y : Tm) : Prop where
  left : Typed S x A
  right : Typed S y A
  equal : Equal S x y A

variable {S : Signature} {A B x y z : Tm} {i j : Nat} {T : Sem}

/-- a typed equality is enough for the syntactic part. -/
theorem CheckedPair.ofEq (sig : CheckedTables S) (eq : Equal S x y A) : CheckedPair S A x y :=
  ⟨(eq.ends sig .nil).1, (eq.ends sig .nil).2.1, eq⟩

/-- a related pair has both typings and their equality. -/
theorem Related.checked (h : Related S A x y) : CheckedPair S A x y := by
  obtain ⟨_, _, _, a, b, e, _⟩ := h
  exact ⟨a, b, e⟩

/-- add the semantic test at an interpretation of the type. -/
theorem CheckedPair.related (h : CheckedPair S A x y) (m : Meaning S i A T)
    (test : T.rel x y) : Related S A x y :=
  ⟨_, _, m, h.left, h.right, h.equal, test⟩

/-- read a related pair at any interpretation of its type. -/
theorem Related.atMeaning (h : Related S A x y) (m : Meaning S i A T) : El S T A x y := by
  obtain ⟨_, _, other, e⟩ := h
  cases other.unique m
  exact e

/-- symmetry at a closed type. -/
theorem Related.symm (h : Related S A x y) : Related S A y x := by
  obtain ⟨_, _, m, e⟩ := h
  exact ⟨_, _, m, m.per.flip e⟩

/-- transitivity at a closed type. -/
theorem Related.trans (h : Related S A x y) (k : Related S A y z) : Related S A x z := by
  obtain ⟨_, _, m, e⟩ := h
  exact ⟨_, _, m, m.per.chain e (k.atMeaning m)⟩

/-- the left term is related to itself. -/
theorem Related.left (h : Related S A x y) : Related S A x x := h.trans h.symm

/-- the right term is related to itself. -/
theorem Related.right (h : Related S A x y) : Related S A y y := h.symm.left

/-- expansion along a typed reduction of the first term. -/
theorem Related.expand (h : Related S A y z) (ty : Typed S x A) (r : Reduces S x y A) :
    Related S A x z := by
  obtain ⟨_, _, m, e⟩ := h
  exact ⟨_, _, m, m.per.head ty r e⟩

/-- expansion on both sides, with a common type. -/
theorem Related.expandBoth {x' y'} (h : Related S A x' y') (pair : CheckedPair S A x y)
    (a : Reduces S x x' A) (b : Reduces S y y' A) : Related S A x y :=
  ((h.expand pair.left a).symm.expand pair.right b).symm

/-- the universe at the indicated level always has an interpretation. -/
theorem sort_meaning (S : Signature) (i : Nat) :
    Meaning S (i + 1) (.sort i) (universeSem S i) :=
  .sort (.refl .sort)

/-- the literal type is interpreted independently of the signature. -/
theorem lit_meaning (S : Signature) :
    Meaning S 0 .litTy (litSem S) := .litTy (.refl .litTy)

/-- decoding at a universe yields one interpretation at the specified level. -/
theorem Related.decode (h : Related S (.sort i) A B) :
    ∃ T, Meaning S i A T ∧ Meaning S i B T :=
  universe_rel.mp (h.atMeaning (sort_meaning _ _)).2.2.2

/-- introduction at a universe. -/
theorem CheckedPair.types (h : CheckedPair S (.sort i) A B)
    (a : Meaning S i A T) (b : Meaning S i B T) : Related S (.sort i) A B :=
  h.related (sort_meaning _ _) (universe_rel.mpr ⟨T, a, b⟩)

/-- conversion along related types. -/
theorem Related.convert (h : Related S A x y) (types : Related S (.sort i) A B) :
    Related S B x y := by
  obtain ⟨_, a, b⟩ := types.decode
  exact ⟨_, _, b, (h.atMeaning a).convert types.checked.equal⟩

/-- related terms of the empty type are blocked. -/
theorem Related.void (h : Related S .void x y) : Blocked S x ∧ Blocked S y :=
  (h.atMeaning (i := 0) (T := voidSem S) (.void (.refl .void))).2.2.2

/-- **typed equal blocked terms are related at every interpreted type.** -/
theorem Interp.reflect (m : Meaning S i A T) : ∀ {x y}, CheckedPair S A x y →
    Blocked S x → Blocked S y → T.rel x y := by
  induction m with
  | neutral => exact fun _ a b => ⟨a, b⟩
  | sort r =>
    intro x y h a b
    exact universe_rel.mpr ⟨neutralSem S, .neutral (.conv h.left r.2.2) a,
      .neutral (.conv h.right r.2.2) b⟩
  | void => exact fun _ a b => ⟨a, b⟩
  | litTy => exact fun _ a b => .inl ⟨a, b⟩
  | id => exact fun _ a b => .inl ⟨a, b⟩
  | @pi A k B C m n SB F r dom _ _ eq _ ih _ =>
    intro x y h a b
    intro u v e
    have l : Typed S (.app k x u) (C.inst u) := .app (.conv h.left r.2.2) e.1
    have q : Equal S (.app k x u) (.app k y v) (C.inst u) :=
      .appCong (.convEq h.equal r.2.2) e.2.2.1
    have t : Typed S (.app k y v) (C.inst u) :=
      .conv (.app (.conv h.right r.2.2) e.2.1) (.symm (eq u v e))
    exact ⟨l, t, q, ih u v e ⟨l, t, q⟩ (a.app k u) (b.app k v)⟩
  | data => exact fun _ a b => .blocked a b

/-- blocked terms are related at an interpreted type. -/
theorem CheckedPair.blocked (h : CheckedPair S A x y) (m : Meaning S i A T) (a : Blocked S x)
    (b : Blocked S y) : Related S A x y := h.related m (m.reflect h a b)

/-- choose a meaning for each type that has one. -/
noncomputable def meaningOf (S : Signature) (A : Tm) : Sem := by
  classical
  exact if h : ∃ T, ∃ i, Meaning S i A T then h.choose else (voidSem S)

/-- the choice agrees with every interpretation at every level. -/
theorem Interp.chosen (m : Meaning S i A T) : meaningOf S A = T := by
  unfold meaningOf
  have e : ∃ T, ∃ i, Meaning S i A T := ⟨_, _, m⟩
  rw [dite_eq_left e]
  obtain ⟨_, d⟩ := e.choose_spec
  exact d.unique m

/-- the choice can be used without exposing a level. -/
theorem Related.chosen (h : Related S A x y) : El S (meaningOf S A) A x y := by
  obtain ⟨_, _, m, e⟩ := h
  rw [m.chosen]
  exact e

end LambdaP.Full.Open
