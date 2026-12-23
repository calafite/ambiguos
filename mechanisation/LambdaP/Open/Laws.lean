/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Model

/-!
# laws of the interpretation

interpretation is closed under typed reduction of types, depends only on the
universes below its level, and assigns one semantic type to each type.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {Sg : Signature} 
/-- **a type which reduces to an interpreted type is interpreted alike.** -/
theorem Interp.expand {univ m A S A'} (h : Interp Sg univ m A S)
    (typed : Typed Sg A' (.sort m)) (red : Reduces Sg A' A (.sort m)) :
    Interp Sg univ m A' S := by
  cases h with
  | neutral t b => exact .neutral typed (b.expand red.1)
  | sort r => exact .sort (red.trans r)
  | void r => exact .void (red.trans r)
  | litTy r => exact .litTy (red.trans r)
  | id r c x y => exact .id (red.trans r) c x y
  | pi r d f g q => exact .pi (red.trans r) d f g q
  | data r a b c d e f g h => exact .data (red.trans r) a b c d e f g h

/-- interpretation only consults the universes below its level. -/
theorem Interp.universes {univ univ' m A S} (h : Interp Sg univ m A S) :
    (∀ k, k < m → univ k = univ' k) → Interp Sg univ' m A S := by
  induction h with
  | neutral t b => intro _; exact .neutral t b
  | @sort A j r =>
      intro agree
      rw [agree j (Nat.lt_succ_self j)]
      exact .sort r
  | void r => intro _; exact .void r
  | litTy r => intro _; exact .litTy r
  | id r _ x y ih => intro agree; exact .id r (ih agree) x y
  | pi r _ _ _ q ihB ihF ihG =>
      intro agree
      exact .pi r
        (ihB fun k h => agree k (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)))
        (fun a b e => ihF a b e fun k h => agree k (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))
        (fun a b e => ihG a b e fun k h => agree k (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))
        q
  | data r family member ix bound _ _ q children ihF ihG =>
      intro agree
      exact .data r family member ix bound
        (fun Γ t c c' s s' d tele => ihF Γ t c c' s s' d tele fun k h =>
          agree k (Nat.lt_of_lt_of_le h (bound Γ t d)))
        (fun Γ t c c' s s' d tele => ihG Γ t c c' s s' d tele fun k h =>
          agree k (Nat.lt_of_lt_of_le h (bound Γ t d))) q children

/-- the universe relates two types which one semantic type interprets. -/
theorem universe_rel {j X Y} : (universeSem Sg j).rel X Y ↔
    ∃ S, Meaning Sg j X S ∧ Meaning Sg j Y S := by
  have agree : ∀ k, k < j →
      (if _ : k < j then universeSem Sg k else voidSem Sg) = universeSem Sg k := by
    intro k h; rw [dite_eq_left h]
  rw [universeSem]
  constructor
  · rintro ⟨S, a, b⟩
    exact ⟨S, a.universes agree, b.universes agree⟩
  · rintro ⟨S, a, b⟩
    exact ⟨S, a.universes fun k h => (agree k h).symm, b.universes fun k h => (agree k h).symm⟩

/-! ## telescopes -/

/-- a telescope extends the substitutions by the spines. -/
theorem Tele.extends_ {Φ Γ b b' s s' c c'} (h : Tele Sg Φ Γ b b' s s' c c') :
    c = s.spineSub b ∧ c' = s'.spineSub b' := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

/-- related spines along two telescopes are related along their
concatenation. -/
theorem Tele.append {Φ Γ Δ b b' s s' c c' u u' d d'} (first : Tele Sg Φ Γ b b' s s' c c')
    (second : Tele Sg Φ Δ c c' u u' d d') :
    Tele Sg Φ (Γ ++ Δ) b b' (s.append u) (s'.append u') d d' := by
  induction first with
  | nil => exact second
  | cons e _ ih => exact .cons e (ih second)

/-- two choices of semantic types which agree on everything a telescope reaches
relate the same spines. `seen` is the part of the telescope already passed. -/
theorem Tele.agree {Φ Ψ : Tm → Sem} {base : Sub} {good : List Tm → Tm → Prop}
    (agree : ∀ Γ t s s' c c', good Γ t → Tele Sg Φ Γ base base s s' c c' →
      Φ (t.subst c) = Ψ (t.subst c)) :
    ∀ (Δ seen : List Tm) (s₀ s₀' : Tm) (b b' : Sub),
      (∀ before t after, Δ = before ++ t :: after → good (seen ++ before) t) →
      (∀ Δ' u u' d d', Tele Sg Φ Δ' b b' u u' d d' →
        ∃ w w', Tele Sg Φ (seen ++ Δ') base base w w' d d') →
      Tele Sg Φ seen base base s₀ s₀' b b' →
      ∀ s s' c c', (Tele Sg Φ Δ b b' s s' c c' ↔ Tele Sg Ψ Δ b b' s s' c c') := by
  intro Δ
  induction Δ with
  | nil =>
      intro seen s₀ s₀' b b' _ _ _ s s' c c'
      constructor <;> intro h <;> cases h <;> exact .nil
  | cons t ts ih =>
      intro seen s₀ s₀' b b' covered extend reached s s' c c'
      have here : Φ (t.subst b) = Ψ (t.subst b) := by
        have g := covered [] t ts rfl
        rw [List.append_nil] at g
        exact agree _ _ _ _ _ _ g reached
      have next : ∀ x y, El Sg (Φ (t.subst b)) (t.subst b) x y →
          ∀ s s' c c', (Tele Sg Φ ts (Sub.cons x b) (Sub.cons y b') s s' c c' ↔
            Tele Sg Ψ ts (Sub.cons x b) (Sub.cons y b') s s' c c') := by
        intro x y e
        have step : ∀ Δ' u u' d d', Tele Sg Φ Δ' (Sub.cons x b) (Sub.cons y b') u u' d d' →
            ∃ w w', Tele Sg Φ ((seen ++ [t]) ++ Δ') base base w w' d d' := by
          intro Δ' u u' d d' h
          obtain ⟨w, w', whole⟩ := extend (t :: Δ') _ _ _ _ (.cons e h)
          exact ⟨w, w', by rw [List.append_assoc]; exact whole⟩
        obtain ⟨w, w', one⟩ := step [] _ _ _ _ .nil
        rw [List.append_nil] at one
        refine ih (seen ++ [t]) w w' _ _ (fun before u after h => ?_) step one
        rw [List.append_assoc]
        exact covered (t :: before) u after (by rw [h]; rfl)
      constructor
      · intro h
        cases h with
        | cons e rest => exact .cons (here ▸ e) ((next _ _ e _ _ _ _).1 rest)
      · intro h
        cases h with
        | cons e rest =>
            have e' : El Sg (Φ (t.subst b)) (t.subst b) _ _ := here.symm ▸ e
            exact .cons e' ((next _ _ e' _ _ _ _).2 rest)

/-! ## declared telescopes -/

/-- two choices of semantic types which agree wherever both reach agree
wherever the first reaches. -/
theorem Declared.agree {F : Family} {Φ Ψ : Tm → Sem} {base : Sub}
    (both : ∀ Γ t s s' c c', Declared F Γ t → Tele Sg Φ Γ base base s s' c c' →
      Tele Sg Ψ Γ base base s s' c c' → Φ (t.subst c) = Ψ (t.subst c)) :
    ∀ Γ t s s' c c', Declared F Γ t → Tele Sg Φ Γ base base s s' c c' →
      Φ (t.subst c) = Ψ (t.subst c) := by
  suffices h : ∀ n Γ t s s' c c', Γ.length = n → Declared F Γ t →
      Tele Sg Φ Γ base base s s' c c' → Φ (t.subst c) = Ψ (t.subst c) from
    fun Γ t s s' c c' => h _ Γ t s s' c c' rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro Γ t s s' c c' size d tele
      refine both _ _ _ _ _ _ d tele ?_
      let good : List Tm → Tm → Prop := fun Δ u => Declared F Δ u ∧ Δ.length < n
      have shorter : ∀ Δ u w w' e e', good Δ u → Tele Sg Φ Δ base base w w' e e' →
          Φ (u.subst e) = Ψ (u.subst e) :=
        fun Δ u w w' e e' g h => ih _ g.2 Δ u w w' e e' rfl g.1 h
      refine (Tele.agree (good := good) shorter Γ [] .nil .nil base base
        (fun before u after split => ?_) (fun _ _ _ _ _ h => ⟨_, _, h⟩) .nil _ _ _ _).1 tele
      refine ⟨d.covered before u after split, ?_⟩
      rw [← size, split]
      simp

/-- agreeing semantic types relate the same spines of a covered telescope
starting at the base. -/
theorem Tele.swap {F : Family} {Φ Ψ : Tm → Sem} {base : Sub}
    (agree : ∀ Γ t s s' c c', Declared F Γ t → Tele Sg Φ Γ base base s s' c c' →
      Φ (t.subst c) = Ψ (t.subst c))
    {Γ} (covered : Covered F Γ) (s s' c c') :
    Tele Sg Φ Γ base base s s' c c' ↔ Tele Sg Ψ Γ base base s s' c c' :=
  Tele.agree (good := Declared F) agree Γ [] .nil .nil base base
    (fun before t after split => covered before t after split)
    (fun _ _ _ _ _ h => ⟨_, _, h⟩) .nil s s' c c'

/-! ## the relation on families only depends on the reached semantic types -/

/-- what is known about the substitutions of a field list in the middle of a
constructor. -/
def Reached (Sg : Signature) (Φ : Tm → Sem) (F : Family) (base : Sub) (args : List Arg)
    (l r : Sub) : Prop :=
  ∃ M ∈ F.members, ∃ C ∈ M.ctors, ∃ before, C.args = before ++ args ∧
    ∃ w w', Tele Sg Φ (before.filterMap Arg.ordinary?) base base w w' l r

/-- the invariant of the two induction proofs about families. -/
def Invariant (Sg : Signature) (Φ : Tm → Sem) (F : Family) (p : Tm) :
    DataMode → Prop
  | .value _ _ _ _ => True
  | .fields args l r _ _ => Reached Sg Φ F (p.spineSub blank) args l r

/-- **the relation of a family only depends on the semantic types which its
declaration reaches.** -/
theorem DataRel.agree {f F p} {Φ Ψ : Tm → Sem}
    (agree : ∀ Γ t s s' c c', Declared F Γ t →
      Tele Sg Φ Γ (p.spineSub blank) (p.spineSub blank) s s' c c' →
        Φ (t.subst c) = Ψ (t.subst c))
    {m} (d : DataRel Sg Φ f F p m) : Invariant Sg Φ F p m → DataRel Sg Ψ f F p m := by
  induction d with
  | blocked l r => intro _; exact .blocked l r
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ea eb ra rb _ left right ih =>
      intro _
      have inM := List.mem_of_getElem? member
      have inC := List.mem_of_getElem? ctor
      have covered : Covered F M.indices := fun before t after split => .index inM split
      exact .value member ctor ea eb ra rb
        (ih ⟨M, inM, C, inC, [], rfl, _, _, .nil⟩)
        (left.imp fun _ h => h.imp fun _ t => (Tele.swap agree covered _ _ _ _).1 t)
        (right.imp fun _ h => h.imp fun _ t => (Tele.swap agree covered _ _ _ _).1 t)
  | done => intro _; exact .done
  | @ordinary k t rest l r x y s s' e _ ih =>
      rintro ⟨M, inM, C, inC, before, shape, w, w', reach⟩
      have same := agree _ _ _ _ _ _ (.ordinary inM inC shape) reach
      refine .ordinary (same ▸ e) (ih ⟨M, inM, C, inC, before ++ [.ordinary k t],
        by rw [shape, List.append_assoc]; rfl, ?_⟩)
      rw [List.filterMap_append]
      exact ⟨_, _, reach.append (.cons e .nil)⟩
  | @recursive k tele j indices rest l r x y s s' _ typed _ ihChild ihRest =>
      rintro ⟨M, inM, C, inC, before, shape, w, w', reach⟩
      refine .recursive (fun z z' c c' h => ?_) typed
        (ihRest ⟨M, inM, C, inC, before ++ [.recursive k tele j indices],
          by rw [shape, List.append_assoc]; rfl, ?_⟩)
      · have back := (Tele.agree (good := Declared F) agree (tele.map Prod.snd)
          (before.filterMap Arg.ordinary?) w w' l r
          (fun earlier t later split => covered_domain inM inC shape _ t later
            (by rw [split, List.append_assoc]))
          (fun _ _ _ _ _ more => ⟨_, _, reach.append more⟩) reach z z' c c').2 h
        exact ihChild z z' c c' back trivial
      · rw [List.filterMap_append]
        simp only [List.filterMap_cons, Arg.ordinary?, List.filterMap_nil, List.append_nil]
        exact ⟨_, _, reach⟩

/-! ## one semantic type per type -/

/-- **interpretation is functional**, across levels. -/
theorem Interp.unique {univ m A S} (first : Interp Sg univ m A S) :
    ∀ {m' S'}, Interp Sg univ m' A S' → S = S' := by
  induction first with
  | neutral _ b =>
      intro m' S' second
      cases second with
      | neutral => rfl
      | sort r => exact (b.no_value r.1 trivial).elim
      | void r => exact (b.no_value r.1 trivial).elim
      | litTy r => exact (b.no_value r.1 trivial).elim
      | id r _ _ _ => exact (b.no_value r.1 trivial).elim
      | pi r _ _ _ _ => exact (b.no_value r.1 trivial).elim
      | data r _ _ _ _ _ _ _ _ => exact (b.no_value r.1 trivial).elim
  | sort r =>
      intro m' S' second
      cases second with
      | neutral _ b => exact (b.no_value r.1 trivial).elim
      | sort r' => cases Reduces.unique r r' trivial trivial; rfl
      | void r' => cases Reduces.unique r r' trivial trivial
      | litTy r' => cases Reduces.unique r r' trivial trivial
      | id r' _ _ _ => cases Reduces.unique r r' trivial trivial
      | pi r' _ _ _ _ => cases Reduces.unique r r' trivial trivial
      | data r' _ _ _ _ _ _ _ _ => cases Reduces.unique r r' trivial trivial
  | void r =>
      intro m' S' second
      cases second with
      | void _ => rfl
      | neutral _ b => exact (b.no_value r.1 trivial).elim
      | sort r' => cases Reduces.unique r r' trivial trivial
      | litTy r' => cases Reduces.unique r r' trivial trivial
      | id r' _ _ _ => cases Reduces.unique r r' trivial trivial
      | pi r' _ _ _ _ => cases Reduces.unique r r' trivial trivial
      | data r' _ _ _ _ _ _ _ _ => cases Reduces.unique r r' trivial trivial
  | litTy r =>
      intro m' S' second
      cases second with
      | litTy _ => rfl
      | neutral _ b => exact (b.no_value r.1 trivial).elim
      | sort r' => cases Reduces.unique r r' trivial trivial
      | void r' => cases Reduces.unique r r' trivial trivial
      | id r' _ _ _ => cases Reduces.unique r r' trivial trivial
      | pi r' _ _ _ _ => cases Reduces.unique r r' trivial trivial
      | data r' _ _ _ _ _ _ _ _ => cases Reduces.unique r r' trivial trivial
  | id r _ _ _ ih =>
      intro m' S' second
      cases second with
      | id r' c' _ _ =>
          cases Reduces.unique r r' trivial trivial
          rw [ih c']
      | neutral _ b => exact (b.no_value r.1 trivial).elim
      | sort r' => cases Reduces.unique r r' trivial trivial
      | void r' => cases Reduces.unique r r' trivial trivial
      | litTy r' => cases Reduces.unique r r' trivial trivial
      | pi r' _ _ _ _ => cases Reduces.unique r r' trivial trivial
      | data r' _ _ _ _ _ _ _ _ => cases Reduces.unique r r' trivial trivial
  | @pi A k B C m n SB F r _ _ _ _ ihB ihF _ =>
      intro m' S' second
      cases second with
      | @pi _ _ _ _ _ _ SB' F' r' dom' fam' _ _ =>
          cases Reduces.unique r r' trivial trivial
          cases ihB dom'
          have same : ∀ a b, El Sg SB B a b → F a = F' a :=
            fun a b e => ihF a b e (fam' a b e)
          simp only [piSem, Sem.mk.injEq, and_true]
          funext g h
          exact propext
            ⟨fun t a b e => same a b e ▸ t a b e, fun t a b e => (same a b e).symm ▸ t a b e⟩
      | neutral _ b => exact (b.no_value r.1 trivial).elim
      | sort r' => cases Reduces.unique r r' trivial trivial
      | void r' => cases Reduces.unique r r' trivial trivial
      | litTy r' => cases Reduces.unique r r' trivial trivial
      | id r' _ _ _ => cases Reduces.unique r r' trivial trivial
      | data r' _ _ _ _ _ _ _ _ => cases Reduces.unique r r' trivial trivial
  | @data A f F j M p ix e e' Φ level r family member indices _ types _ _ _ ih _ =>
      intro m' S' second
      cases second with
      | @data _ _ F' _ M' _ _ _ _ Ψ level' r' family' member' _ _ types' _ _ _ =>
          cases Reduces.unique r r' trivial trivial
          rw [family] at family'; cases family'
          have agree := Declared.agree (Sg := Sg) (F := F) (Φ := Φ) (Ψ := Ψ)
            (base := p.spineSub blank) fun Γ t s s' c c' d one two =>
              ih Γ t c c' s s' d one (types' Γ t c c' s s' d two)
          have back : ∀ Γ t s s' c c', Declared F Γ t →
              Tele Sg Ψ Γ (p.spineSub blank) (p.spineSub blank) s s' c c' →
                Ψ (t.subst c) = Φ (t.subst c) := fun Γ t s s' c c' d h =>
            (agree Γ t s s' c c' d ((Tele.swap agree d.covered _ _ _ _).2 h)).symm
          simp only [dataSem, Sem.mk.injEq, and_true]
          funext a b
          exact propext ⟨fun h => h.agree agree trivial, fun h => h.agree back trivial⟩
      | neutral _ b => exact (b.no_value r.1 trivial).elim
      | sort r' => cases Reduces.unique r r' trivial trivial
      | void r' => cases Reduces.unique r r' trivial trivial
      | litTy r' => cases Reduces.unique r r' trivial trivial
      | id r' _ _ _ => cases Reduces.unique r r' trivial trivial
      | pi r' _ _ _ _ => cases Reduces.unique r r' trivial trivial

end LambdaP.Full.Open
