/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Declarations

/-!
# the model

a semantic type relates closed terms and says which runtime values realise
them. types are interpreted through their weak head normal forms, a universe
referring only to lower levels. families are interpreted by inductive relations
over the semantic types of their declared telescopes.
-/

namespace LambdaP.Full

variable (Sg : Signature)

/-- closed typing. -/
abbrev Typed (a A : Tm) : Prop := Judg Sg [] (.typed a A)

/-- closed typed equality. -/
abbrev Equal (a b A : Tm) : Prop := Judg Sg [] (.equal a b A)

/-- the head form of a type which a semantic type interprets. two types interpreted by one semantic
type have the same head form, so a product is never convertible to a family member. -/
inductive Shape where
  | universe
  | void
  | lit
  | id
  | pi
  | data
  | other

/-- a chain of typed conversions of closed types. each link carries its own universe. -/
inductive TypePath : Tm → Tm → Prop where
  | refl {A} : TypePath A A
  | step {A B C i} : Equal Sg A B (.sort i) → TypePath B C → TypePath A C

/-- the nesting of ordinary declared types. recursive occurrences stay
within the same node and are handled by induction on the value. -/
inductive Nest where
  | leaf
  | node (below : List Tm → Tm → Tm → Nest)

/-- a semantic type. products also record the conversion classes of the
domain and the fibres reached at witnessed arguments. -/
structure Sem where
  rel : Tm → Tm → Prop
  real : Tm → Val → Prop
  shape : Shape := .other
  parts : Option ((Tm → Prop) × (Tm → Tm → Prop)) := none
  nest : Nest := .leaf

/-- semantically related terms of a type. -/
def El (S : Sem) (A a b : Tm) : Prop :=
  Typed Sg a A ∧ Typed Sg b A ∧ Equal Sg a b A ∧ S.rel a b

/-- reduction which is also a typed equality. -/
def Reduces (a w A : Tm) : Prop := Steps Sg a w ∧ Typed Sg w A ∧ Equal Sg a w A

-- the runtime environment of the erased code.
variable (run : Runtime)

/-- every successful run of the expression returns a value satisfying the
predicate. -/
def Realises (env : Val) (expr : Expr) (P : Val → Prop) : Prop :=
  ∀ steps unfoldings value, Eval run env expr steps unfoldings value → P value

/-! ## telescopes -/

/-- relates two spines along a closed telescope, under a choice of semantic
type for each instance, and returns the two extended substitutions. -/
inductive Tele (Φ : Tm → Sem) : List Tm → Sub → Sub → Tm → Tm → Sub → Sub → Prop where
  | nil {b b'} : Tele Φ [] b b' .nil .nil b b'
  | cons {t ts b b' x y s s' c c'} : El Sg (Φ (t.subst b)) (t.subst b) x y →
      Tele Φ ts (Sub.cons x b) (Sub.cons y b') s s' c c' →
      Tele Φ (t :: ts) b b' (.cons x s) (.cons y s') c c'

/-! ## families -/

/-- the type of a recursive field after closing its ordinary context.
the parameters are already closed and do not belong to that context. -/
def childType (f : Nat) (p : Tm) (tele : List (Bool × Tm)) (j : Nat)
    (ix : Tm) (b : Sub) : Tm :=
  pis (substTele b 0 tele)
    (.data f j (p.rename (· + tele.length)) (ix.subst (Sub.upN tele.length b)))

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

/-- what a judgement of the relation on values says. -/
inductive DataMode where
  /-- two terms of a member at some indices. -/
  | value (member : Nat) (indices a b : Tm)
  /-- two field spines of a constructor, under two substitutions. -/
  | fields (args : List Arg) (left right : Sub) (s s' : Tm)

/-- the relation which interprets the members of a family at fixed
parameters. both heads carry parameters equal to those of the type. -/
inductive DataRel (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) : DataMode → Prop where
  | value {j ix a b c C M p₁ a₁ p₂ a₂} : F.members[j]? = some M →
      M.ctors[c]? = some C →
      Judg Sg [] (.fieldsEqual p p₁ (bound F.params) blank) →
      Judg Sg [] (.fieldsEqual p p₂ (bound F.params) blank) →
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
      El Sg { rel := fun _ _ => True, real := fun _ _ => True }
        (childType f p tele j indices l) x y →
      DataRel Φ f F p (.fields rest l r s s') →
      DataRel Φ f F p (.fields (.recursive k tele j indices :: rest) l r (.cons x s) (.cons y s'))

/-- what a judgement of the realisation of values says. -/
inductive RealMode where
  /-- a value realising a term of a member. -/
  | value (member : Nat) (indices a : Tm) (v : Val)
  /-- the retained values of a field spine. -/
  | fields (args : List Arg) (base : Sub) (s : Tm) (v : Val)
  /-- a value realising a function into a member. -/
  | function (tele : List (Bool × Tm)) (base : Sub) (member : Nat) (indices x : Tm) (v : Val)

/-- the runtime values which realise the members of a family. -/
inductive DataReal (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) : RealMode → Prop where
  | value {j ix a c C M p₁ a₁ v} : F.members[j]? = some M → M.ctors[c]? = some C →
      Reduces Sg a (.con f j c p₁ a₁) (.data f j p ix) →
      DataReal Φ f F p (.fields C.args (p.spineSub blank) a₁ v) →
      DataReal Φ f F p (.value j ix a (.con (tag f j c) v))
  | done {b} : DataReal Φ f F p (.fields [] b .nil .nil)
  | kept {t rest b x s w v} : El Sg (Φ (t.subst b)) (t.subst b) x x → (Φ (t.subst b)).real x w →
      DataReal Φ f F p (.fields rest (Sub.cons x b) s v) →
      DataReal Φ f F p (.fields (.ordinary true t :: rest) b (.cons x s) (.pair w v))
  | dropped {t rest b x s v} : El Sg (Φ (t.subst b)) (t.subst b) x x → DataReal Φ f F p (.fields rest (Sub.cons x b) s v) →
      DataReal Φ f F p (.fields (.ordinary false t :: rest) b (.cons x s) v)
  | keptRec {tele j indices rest b x s w v} :
      DataReal Φ f F p (.function tele b j indices x w) →
      DataReal Φ f F p (.fields rest b s v) →
      DataReal Φ f F p (.fields (.recursive true tele j indices :: rest) b (.cons x s)
        (.pair w v))
  | droppedRec {tele j indices rest b x s v} : DataReal Φ f F p (.fields rest b s v) →
      DataReal Φ f F p (.fields (.recursive false tele j indices :: rest) b (.cons x s) v)
  | child {b j indices x v} : DataReal Φ f F p (.value j (indices.subst b) x v) →
      DataReal Φ f F p (.function [] b j indices x v)
  | keptArg {t rest b j indices x env body} :
      (∀ z w, El Sg (Φ (t.subst b)) (t.subst b) z z → (Φ (t.subst b)).real z w →
        ∀ steps unfoldings value, Eval run (.pair w env) body steps unfoldings value →
          DataReal Φ f F p (.function rest (Sub.cons z b) j indices (.app true x z) value)) →
      DataReal Φ f F p (.function ((true, t) :: rest) b j indices x (.clos env body))
  | droppedArg {t rest b j indices x v} :
      (∀ z, El Sg (Φ (t.subst b)) (t.subst b) z z →
        DataReal Φ f F p (.function rest (Sub.cons z b) j indices (.app false x z) v)) →
      DataReal Φ f F p (.function ((false, t) :: rest) b j indices x v)

/-! ## the semantic types of the formers -/

/-- the empty type. -/
def voidSem : Sem := { rel := fun _ _ => False, real := fun _ _ => False, shape := .void }

/-- literals. -/
def litSem : Sem where
  shape := .lit
  rel a b := ∃ v, Reduces Sg a (.lit v) .litTy ∧ Reduces Sg b (.lit v) .litTy
  real a v := ∃ n, Reduces Sg a (.lit n) .litTy ∧ v = .lit n

/-- identity: the endpoints are related and both proofs reduce to
reflexivity. -/
def idSem (C : Tm) (SC : Sem) (x y : Tm) : Sem where
  shape := .id
  rel p q := El Sg SC C x y ∧
    Equal Sg p (.refl C x) (.id C x y) ∧ Equal Sg q (.refl C x) (.id C x y) ∧
    (∃ C' x', Reduces Sg p (.refl C' x') (.id C x y)) ∧
    ∃ C' x', Reduces Sg q (.refl C' x') (.id C x y)
  real _ _ := True

/-- dependent functions. -/
def piSem (kept : Bool) (B C : Tm) (SB : Sem) (F : Tm → Sem) : Sem where
  shape := .pi
  parts := some (TypePath Sg B, fun a D => El Sg SB B a a ∧ TypePath Sg (C.inst a) D)
  rel f g := ∀ a b, El Sg SB B a b → El Sg (F a) (C.inst a) (.app kept f a) (.app kept g b)
  real f v :=
    match kept with
    | true => ∃ env body, v = .clos env body ∧
        ∀ a w, El Sg SB B a a → SB.real a w →
          Realises run (.pair w env) body ((F a).real (.app true f a))
    | false => ∀ a, El Sg SB B a a → (F a).real (.app false f a) v

/-- the ordinary types below a family at a parameter instance, indexed by
declaration and local argument spine. no choice of a head spelling is needed. -/
noncomputable def familyNest (Φ : Tm → Sem) (F : Family) (p : Tm) : Nest := by
  classical
  exact .node fun Δ t a =>
    if Declared F Δ t ∧ Spines Sg Φ Δ (p.spineSub blank) a a then
      (Φ (t.subst (a.spineSub (p.spineSub blank)))).nest
    else .leaf

/-- a member of a family at parameters and indices. -/
noncomputable def dataSem (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) (j : Nat) (ix : Tm) : Sem :=
  ⟨fun a b => DataRel Sg Φ f F p (.value j ix a b),
    fun a v => DataReal Sg run Φ f F p (.value j ix a v), .data, none, familyNest Sg Φ F p⟩

/-! ## the interpretation of types -/

/-- the interpretation of types, given the universes. -/
inductive Interp (univ : Nat → Sem) : Nat → Tm → Sem → Prop where
  | sort {A j} : Reduces Sg A (.sort j) (.sort (j + 1)) → Interp univ (j + 1) A (univ j)
  | void {A} : Reduces Sg A .void (.sort 0) → Interp univ 0 A voidSem
  | litTy {A} : Reduces Sg A .litTy (.sort 0) → Interp univ 0 A (litSem Sg)
  | id {A C x y m SC} : Reduces Sg A (.id C x y) (.sort m) → Interp univ m C SC →
      El Sg SC C x x → El Sg SC C y y → Interp univ m A (idSem Sg C SC x y)
  | pi {A k B C m n SB F} : Reduces Sg A (.pi k B C) (.sort (max m n)) → Interp univ m B SB →
      (∀ a b, El Sg SB B a b → Interp univ n (C.inst a) (F a)) →
      (∀ a b, El Sg SB B a b → Interp univ n (C.inst b) (F a)) →
      (∀ a b, El Sg SB B a b → Equal Sg (C.inst a) (C.inst b) (.sort n)) →
      Interp univ (max m n) A (piSem Sg run k B C SB F)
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
      Interp univ F.level A (dataSem Sg run Φ f F p j ix)

/-- the universe of a level: two types are related when one semantic type
interprets both. the lower universes are built by recursion on the level. -/
def universeSem (j : Nat) : Sem :=
  ⟨fun X Y => ∃ S,
      Interp Sg run (fun k => if _ : k < j then universeSem k else voidSem) j X S ∧
      Interp Sg run (fun k => if _ : k < j then universeSem k else voidSem) j Y S,
    fun _ _ => True, .universe, none, .leaf⟩
termination_by j

/-- the interpretation of types. -/
abbrev Meaning : Nat → Tm → Sem → Prop := Interp Sg run (universeSem Sg run)

end LambdaP.Full
