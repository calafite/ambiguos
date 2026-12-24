/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Neutral

/-!
# an interpretation with blocked terms

the interpretation of types of the closed model, without realisers and with blocked terms at every
type. it makes no claim about canonical forms, so it needs no totality of the tables, and it exists
for every signature whose declarations are well typed. a semantic type also records the head of the
type with the classes of its parts up to typed equality, which gives the injectivity of the type
formers.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

/-- a signature with the context in which terms are interpreted. -/
structure Place extends Signature where
  ctx : Ctx

/-- a place is read as its signature. -/
instance : Coe Place Signature := ⟨Place.toSignature⟩

/-- typing in the context of the place. -/
abbrev Typed (S : Place) (a A : Tm) : Prop := Judg S S.ctx (.typed a A)

/-- typed equality in the context of the place. -/
abbrev Equal (S : Place) (a b A : Tm) : Prop := Judg S S.ctx (.equal a b A)

/-- reduction which is also a typed equality. -/
def Reduces (S : Place) (a w A : Tm) : Prop := Steps S a w ∧ Typed S w A ∧ Equal S a w A

section

variable {S : Place} {a b c u v A B : Tm}

/-- reflexive typed reduction. -/
theorem Reduces.refl (d : Typed S a A) : Reduces S a a A := ⟨.refl _, d, .reflexive d⟩

/-- typed reductions compose. -/
theorem Reduces.trans (first : Reduces S a b A) (second : Reduces S b c A) : Reduces S a c A :=
  ⟨first.1.trans second.1, second.2.1, first.2.2.trans second.2.2⟩

/-- two typed reductions to values from one term end at the same value. -/
theorem Reduces.unique (first : Reduces S a u A) (second : Reduces S a v B)
    (uv : u.IsValue) (vv : v.IsValue) : u = v := first.1.unique S uv vv second.1

/-- typed reduction transports across conversion. -/
theorem Reduces.convert {i : Nat} (h : Reduces S a b A) (eq : Equal S A B (.sort i)) :
    Reduces S a b B := ⟨h.1, .conv h.2.1 eq, .convEq h.2.2 eq⟩

/-- a value reduces only to itself. -/
theorem Reduces.fixed (h : Reduces S a b A) (value : a.IsValue) : a = b := by
  obtain ⟨r, _⟩ := h
  cases r with
  | refl => rfl
  | step r _ => exact (Red.value S r rfl value).elim

end

/-- a chain of typed conversions of types. each link carries its own universe. -/
inductive TypePath (S : Place) : Tm → Tm → Prop where
  | refl {A} : TypePath S A A
  | step {A B C i} : Equal S A B (.sort i) → TypePath S B C → TypePath S A C

/-- the head of a type, with the classes of its parts up to typed equality. -/
inductive Head where
  | universe (level : Nat)
  | void
  | lit
  | neutral
  | id (type left right : Tm → Prop)
  | pi (kept : Bool) (domain : Tm → Prop) (fibre : Tm → Tm → Prop)
  | data (family member : Nat) (params indices : Tm → Prop)

/-- a semantic type. -/
structure Sem where
  rel : Tm → Tm → Prop
  head : Head

variable (Sg : Place)

/-- semantically related terms of a type. -/
def El (S : Sem) (A a b : Tm) : Prop :=
  Typed Sg a A ∧ Typed Sg b A ∧ Equal Sg a b A ∧ S.rel a b

/-- relates two spines along a closed telescope, under a choice of semantic
type for each instance, and returns the two extended substitutions. -/
inductive Tele (Φ : Tm → Sem) : List Tm → Sub → Sub → Tm → Tm → Sub → Sub → Prop where
  | nil {b b'} : Tele Φ [] b b' .nil .nil b b'
  | cons {t ts b b' x y s s' c c'} : El Sg (Φ (t.subst b)) (t.subst b) x y →
      Tele Φ ts (Sub.cons x b) (Sub.cons y b') s s' c c' →
      Tele Φ (t :: ts) b b' (.cons x s) (.cons y s') c c'

/-- related spines with the same base. -/
def Spines (Φ : Tm → Sem) (Γ : List Tm) (base : Sub) (a b : Tm) : Prop :=
  ∃ l r, Tele Sg Φ Γ base base a b l r

/-- field types convert and the recursive indices respect related closing
substitutions. these obligations come from typing the declaration. -/
def Children (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) : Prop :=
  ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ before k tele j ix rest,
    C.args = before ++ .recursive k tele j ix :: rest →
    ∀ s s' l r, Tele Sg Φ (before.filterMap Arg.ordinary?)
      (p.spineSub blank) (p.spineSub blank) s s' l r →
    Equal Sg (childType f p tele j ix l) (childType f p tele j ix r) (.sort F.level) ∧
    ∀ z z' b b', Tele Sg Φ (tele.map Prod.snd) l r z z' b b' →
      Equal Sg (.data f j p (ix.subst b)) (.data f j p (ix.subst b')) (.sort F.level) ∧
      ∃ N, F.members[j]? = some N ∧
        Spines Sg Φ N.indices (p.spineSub blank) (ix.subst b) (ix.subst b')

/-- nothing is asked of a recursive field as a whole beyond its type. -/
def childSem : Sem where
  rel _ _ := True
  head := .neutral

/-- the relation which interprets the members of a family at fixed parameters. two terms are both
blocked, or they reduce to nodes with one constructor and related fields. -/
inductive DataRel (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) : DataMode → Prop where
  | blocked {j ix a b} : Blocked Sg a → Blocked Sg b → DataRel Φ f F p (.value j ix a b)
  | value {j ix a b c C M p₁ a₁ p₂ a₂} : F.members[j]? = some M →
      M.ctors[c]? = some C →
      Judg Sg Sg.ctx (.fieldsEqual p p₁ (bound F.params) blank) →
      Judg Sg Sg.ctx (.fieldsEqual p p₂ (bound F.params) blank) →
      Reduces Sg a (.con f j c p₁ a₁) (.data f j p ix) →
      Reduces Sg b (.con f j c p₂ a₂) (.data f j p ix) →
      DataRel Φ f F p (.fields C.args (p.spineSub blank) (p.spineSub blank) a₁ a₂) →
      Spines Sg Φ M.indices (p.spineSub blank) (resultIndices f F C p a₁) ix →
      Spines Sg Φ M.indices (p.spineSub blank) (resultIndices f F C p a₂) ix →
      DataRel Φ f F p (.value j ix a b)
  | done {l r} : DataRel Φ f F p (.fields [] l r .nil .nil)
  | ordinary {k t rest l r x y s s'} : El Sg (Φ (t.subst l)) (t.subst l) x y →
      DataRel Φ f F p (.fields rest (Sub.cons x l) (Sub.cons y r) s s') →
      DataRel Φ f F p (.fields (.ordinary k t :: rest) l r (.cons x s) (.cons y s'))
  | recursive {k tele j indices rest l r x y s s'} :
      (∀ z z' c c', Tele Sg Φ (tele.map Prod.snd) l r z z' c c' →
        DataRel Φ f F p (.value j (indices.subst c)
          (apps x (tele.map Prod.fst) z) (apps y (tele.map Prod.fst) z'))) →
      El Sg childSem (childType f p tele j indices l) x y →
      DataRel Φ f F p (.fields rest l r s s') →
      DataRel Φ f F p (.fields (.recursive k tele j indices :: rest) l r (.cons x s) (.cons y s'))

/-! ## the semantic types of the formers -/

/-- the empty type has blocked terms only. -/
def voidSem : Sem where
  rel a b := Blocked Sg a ∧ Blocked Sg b
  head := .void

/-- a blocked type has blocked terms only. -/
def neutralSem : Sem where
  rel a b := Blocked Sg a ∧ Blocked Sg b
  head := .neutral

/-- literals. -/
def litSem : Sem where
  rel a b := (Blocked Sg a ∧ Blocked Sg b) ∨
    ∃ v, Reduces Sg a (.lit v) .litTy ∧ Reduces Sg b (.lit v) .litTy
  head := .lit

/-- identity: both proofs are blocked, or the endpoints are related and both
proofs reduce to reflexivity. -/
def idSem (C : Tm) (SC : Sem) (x y : Tm) : Sem where
  rel p q := (Blocked Sg p ∧ Blocked Sg q) ∨ (El Sg SC C x y ∧
    Equal Sg p (.refl C x) (.id C x y) ∧ Equal Sg q (.refl C x) (.id C x y) ∧
    (∃ C' x', Reduces Sg p (.refl C' x') (.id C x y)) ∧
    ∃ C' x', Reduces Sg q (.refl C' x') (.id C x y))
  head := .id (TypePath Sg C) (fun z => Equal Sg x z C) (fun z => Equal Sg y z C)

/-- dependent functions. -/
def piSem (kept : Bool) (B C : Tm) (SB : Sem) (F : Tm → Sem) : Sem where
  rel f g := ∀ a b, El Sg SB B a b → El Sg (F a) (C.inst a) (.app kept f a) (.app kept g b)
  head := .pi kept (TypePath Sg B) fun a D => El Sg SB B a a ∧ TypePath Sg (C.inst a) D

/-- a member of a family at parameters and indices. -/
def dataSem (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) (j : Nat) (ix : Tm) : Sem where
  rel a b := DataRel Sg Φ f F p (.value j ix a b)
  head := .data f j (fun q => Judg Sg Sg.ctx (.fieldsEqual p q (bound F.params) blank))
    fun iy => ∀ M, F.members[j]? = some M →
      Judg Sg Sg.ctx (.fieldsEqual ix iy (bound M.indices) (p.spineSub blank))

/-! ## the interpretation of types -/

/-- the interpretation of types, given the universes. -/
inductive Interp (univ : Nat → Sem) : Nat → Tm → Sem → Prop where
  | neutral {A i} : Typed Sg A (.sort i) → Blocked Sg A → Interp univ i A (neutralSem Sg)
  | sort {A j} : Reduces Sg A (.sort j) (.sort (j + 1)) → Interp univ (j + 1) A (univ j)
  | void {A} : Reduces Sg A .void (.sort 0) → Interp univ 0 A (voidSem Sg)
  | litTy {A} : Reduces Sg A .litTy (.sort 0) → Interp univ 0 A (litSem Sg)
  | id {A C x y m SC} : Reduces Sg A (.id C x y) (.sort m) → Interp univ m C SC →
      El Sg SC C x x → El Sg SC C y y → Interp univ m A (idSem Sg C SC x y)
  | pi {A k B C m n SB F} : Reduces Sg A (.pi k B C) (.sort (max m n)) → Interp univ m B SB →
      (∀ a b, El Sg SB B a b → Interp univ n (C.inst a) (F a)) →
      (∀ a b, El Sg SB B a b → Interp univ n (C.inst b) (F a)) →
      (∀ a b, El Sg SB B a b → Equal Sg (C.inst a) (C.inst b) (.sort n)) →
      Interp univ (max m n) A (piSem Sg k B C SB F)
  | data {A f F j M p ix e e'} {Φ : Tm → Sem} {level : List Tm → Tm → Nat} :
      Reduces Sg A (.data f j p ix) (.sort F.level) → Sg.families f = some F →
      F.members[j]? = some M →
      Tele Sg Φ M.indices (p.spineSub blank) (p.spineSub blank) ix ix e e' →
      (∀ Γ t, Declared F Γ t → level Γ t ≤ F.level) →
      (∀ Γ t c c' s s', Declared F Γ t →
        Tele Sg Φ Γ (p.spineSub blank) (p.spineSub blank) s s' c c' →
        Interp univ (level Γ t) (t.subst c) (Φ (t.subst c))) →
      (∀ Γ t c c' s s', Declared F Γ t →
        Tele Sg Φ Γ (p.spineSub blank) (p.spineSub blank) s s' c c' →
        Interp univ (level Γ t) (t.subst c') (Φ (t.subst c))) →
      (∀ Γ t c c' s s', Declared F Γ t →
        Tele Sg Φ Γ (p.spineSub blank) (p.spineSub blank) s s' c c' →
        Equal Sg (t.subst c) (t.subst c') (.sort (level Γ t))) →
      Children Sg Φ f F p →
      Interp univ F.level A (dataSem Sg Φ f F p j ix)

/-- the universe of a level: two types are related when one semantic type
interprets both. the lower universes are built by recursion on the level. -/
def universeSem (j : Nat) : Sem :=
  ⟨fun X Y => ∃ S,
      Interp Sg (fun k => if _ : k < j then universeSem k else voidSem Sg) j X S ∧
      Interp Sg (fun k => if _ : k < j then universeSem k else voidSem Sg) j Y S,
    .universe j⟩
termination_by j

/-- the interpretation of types. -/
abbrev Meaning : Nat → Tm → Sem → Prop := Interp Sg (universeSem Sg)

end LambdaP.Full.Open
