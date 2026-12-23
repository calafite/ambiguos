/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Families

/-!
# equivalence laws for the relation of a family

the relation is symmetric, transitive and closed under typed head expansion,
given the laws of the semantic types which the family reaches.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {Sg : Signature} {Φ : Tm → Sem} {f : Nat} {F : Family} {p : Tm}

/-- related spines compose. -/
theorem Spines.chain {base Γ a b c} (co : Coherent Sg Φ F base) (covered : Covered F Γ)
    (first : Spines Sg Φ Γ base a b) (second : Spines Sg Φ Γ base b c) :
    Spines Sg Φ Γ base a c := by
  obtain ⟨_, m, one⟩ := first
  obtain ⟨m', _, two⟩ := second
  have same : m = m' := by rw [one.extends_.2, two.extends_.1]
  subst same
  have empty : Covered F [] := fun before _ _ shape => by cases before <;> cases shape
  exact ⟨_, _, Tele.chainFrom co Γ [] _ _ _ empty covered.after .root .root _ _ _ _ _ _ one two⟩

/-- related substitutions for a telescope split through a third one. -/
theorem Tele.through {base} (co : Coherent Sg Φ F base) :
    ∀ (Δ seen : List Tm) (l m r : Sub), Covered F seen → CoveredAfter F seen Δ →
      At Sg Φ base seen l m → At Sg Φ base seen m r →
      ∀ z z' c c', Tele Sg Φ Δ l r z z' c c' →
        ∃ d, Tele Sg Φ Δ l m z z c d ∧ Tele Sg Φ Δ m r z z' d c' := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h; exact ⟨_, .nil, .nil⟩
  | cons head ts ih =>
      intro seen l m r passed covered first second z z' c c' h
      cases h with
      | cons e rest =>
          have d := covered.head
          have mr := At.chain co passed first second
          obtain ⟨w, w', reach⟩ := first
          obtain ⟨i, eq⟩ := co.equal _ _ _ _ _ _ d reach
          obtain ⟨v, v', back⟩ := At.flipFrom co passed ⟨w, w', reach⟩
          have same := co.swap _ _ _ _ _ _ _ _ _ d reach back
          have law := co.per _ _ _ _ _ _ d reach
          have self := law.left e
          have moved := (same.symm ▸ self.convert eq : El Sg (Φ (head.subst m)) (head.subst m) _ _)
          have other := (same.symm ▸ e.convert eq : El Sg (Φ (head.subst m)) (head.subst m) _ _)
          obtain ⟨dm, one, two⟩ := ih _ _ _ _ (passed.snoc d) covered.tail
            (At.snoc ⟨w, w', reach⟩ self) (second.snoc other) _ _ _ _ rest
          exact ⟨dm, .cons self one, .cons other two⟩

/-- the invariant of symmetry. -/
def FlipAt (Sg : Signature) (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) :
    DataMode → Prop
  | .value j ix a b => DataRel Sg Φ f F p (.value j ix b a)
  | .fields args l r s s' => Reached Sg Φ F (p.spineSub blank) args l r →
      DataRel Sg Φ f F p (.fields args r l s' s)

/-- what is known about a family in order to prove the laws of its relation. -/
structure Lawful (Sg : Signature) (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) : Prop where
  coherent : Coherent Sg Φ F (p.spineSub blank)
  children : Children Sg Φ f F p

/-- **a related pair moves along related indices.** -/
theorem DataRel.reindex (law : Lawful Sg Φ f F p) {j : Nat} {M : Member} {ix ix' a b}
    (member : F.members[j]? = some M)
    (h : DataRel Sg Φ f F p (.value j ix a b))
    (spines : Spines Sg Φ M.indices (p.spineSub blank) ix ix')
    (eq : Equal Sg (.data f j p ix) (.data f j p ix') (.sort F.level)) :
    DataRel Sg Φ f F p (.value j ix' a b) := by
  cases h with
  | blocked l r => exact .blocked l r
  | value member' ctor ea eb ra rb fields one two =>
      rw [member] at member'
      cases member'
      have covered := covered_indices member
      exact .value member ctor ea eb (ra.convert eq) (rb.convert eq) fields
        (one.chain law.coherent covered spines) (two.chain law.coherent covered spines)

/-- the invariant of the children of a recursive field, at either side. -/
theorem Lawful.child (law : Lawful Sg Φ f F p) {M C before k tele j ix rest l r}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k tele j ix :: rest)
    (reach : At Sg Φ (p.spineSub blank) (before.filterMap Arg.ordinary?) l r) :
    Equal Sg (childType f p tele j ix l) (childType f p tele j ix r) (.sort F.level) ∧
    ∀ z z' b b', Tele Sg Φ (tele.map Prod.snd) l r z z' b b' →
      Equal Sg (.data f j p (ix.subst b)) (.data f j p (ix.subst b')) (.sort F.level) ∧
      ∃ N, F.members[j]? = some N ∧
        Spines Sg Φ N.indices (p.spineSub blank) (ix.subst b) (ix.subst b') := by
  obtain ⟨_, _, one⟩ := reach
  exact law.children M inM C inC before k tele j ix rest shape _ _ _ _ one

/-- one more ordinary argument extends what is reached in a constructor. -/
theorem Reached.ordinary {base : Sub} {k t rest l r x y}
    (h : Reached Sg Φ F base (.ordinary k t :: rest) l r)
    (e : El Sg (Φ (t.subst l)) (t.subst l) x y) :
    Reached Sg Φ F base rest (Sub.cons x l) (Sub.cons y r) := by
  obtain ⟨M, inM, C, inC, before, shape, w, w', reach⟩ := h
  refine ⟨M, inM, C, inC, before ++ [Arg.ordinary k t], by rw [shape, List.append_assoc]; rfl, ?_⟩
  rw [List.filterMap_append]
  exact ⟨_, _, reach.append (.cons e .nil)⟩

/-- a recursive argument does not extend the ordinary context. -/
theorem Reached.recursive {base : Sub} {k tele j ix rest l r}
    (h : Reached Sg Φ F base (.recursive k tele j ix :: rest) l r) :
    Reached Sg Φ F base rest l r := by
  obtain ⟨M, inM, C, inC, before, shape, w, w', reach⟩ := h
  refine ⟨M, inM, C, inC, before ++ [Arg.recursive k tele j ix],
    by rw [shape, List.append_assoc]; rfl, ?_⟩
  rw [List.filterMap_append]
  simp only [List.filterMap_cons, Arg.ordinary?, List.filterMap_nil, List.append_nil]
  exact ⟨_, _, reach⟩

/-- **the relation of a family is symmetric.** -/
theorem DataRel.flip (law : Lawful Sg Φ f F p) {m} (h : DataRel Sg Φ f F p m) :
    FlipAt Sg Φ f F p m := by
  induction h with
  | blocked l r => exact .blocked r l
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ea eb ra rb _ one two ih =>
      exact .value member ctor eb ea rb ra
        (ih ⟨M, List.mem_of_getElem? member, C, List.mem_of_getElem? ctor, [], rfl, _, _, .nil⟩)
        two one
  | done => exact fun _ => .done
  | @ordinary k t rest l r x y s s' e _ ih =>
      intro reached
      have next := reached.ordinary e
      obtain ⟨M, inM, C, inC, before, shape, there⟩ := reached
      have passed := covered_ordinary inM inC shape
      have back := At.flipFrom law.coherent passed there
      exact .ordinary
        (law.coherent.flipEl (.ordinary inM inC shape) there back e) (ih next)
  | @recursive k tele j ix rest l r x y s s' _ typed _ ihChild ihRest =>
      intro reached
      have next := reached.recursive
      obtain ⟨M, inM, C, inC, before, shape, there⟩ := reached
      have passed := covered_ordinary inM inC shape
      have back := At.flipFrom law.coherent passed there
      have here := law.child inM inC shape there
      refine .recursive (fun z z' c c' h => ?_) ?_ (ihRest next)
      · have h' := Tele.flipFrom law.coherent _ _ _ _ (covered_domains inM inC shape)
          back there _ _ _ _ h
        have child := ihChild z' z c' c h'
        obtain ⟨eq, N, member, spines⟩ := here.2 z' z c' c h'
        exact DataRel.reindex law member child spines eq
      · have flipped := typed.2.2.1
        exact ⟨typed.2.1.conv here.1, typed.1.conv here.1, .convEq (.symm flipped) here.1,
          trivial⟩

/-- passing an ordinary argument extends what is reached. -/
theorem At.ordinary {base : Sub} {before k t l r x y}
    (h : At Sg Φ base (before.filterMap Arg.ordinary?) l r)
    (e : El Sg (Φ (t.subst l)) (t.subst l) x y) :
    At Sg Φ base ((before ++ [Arg.ordinary k t]).filterMap Arg.ordinary?) (Sub.cons x l)
      (Sub.cons y r) := by
  rw [List.filterMap_append]
  exact h.snoc e

/-- passing a recursive argument leaves the ordinary context alone. -/
theorem At.recursive {base : Sub} {before k tele j ix l r}
    (h : At Sg Φ base (before.filterMap Arg.ordinary?) l r) :
    At Sg Φ base ((before ++ [Arg.recursive k tele j ix]).filterMap Arg.ordinary?) l r := by
  rw [List.filterMap_append]
  simpa [List.filterMap_cons, Arg.ordinary?] using h

/-- the invariant of transitivity. both lists sit at one point of one
constructor. -/
def ChainAt (Sg : Signature) (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) :
    DataMode → Prop
  | .value j ix a b => ∀ d, DataRel Sg Φ f F p (.value j ix b d) →
      DataRel Sg Φ f F p (.value j ix a d)
  | .fields args l m s s' => ∀ before r s'', Inside F before args →
      At Sg Φ (p.spineSub blank) (before.filterMap Arg.ordinary?) l m →
      At Sg Φ (p.spineSub blank) (before.filterMap Arg.ordinary?) m r →
        DataRel Sg Φ f F p (.fields args m r s' s'') →
        DataRel Sg Φ f F p (.fields args l r s s'')

/-- **the relation of a family is transitive.** -/
theorem DataRel.chain (law : Lawful Sg Φ f F p) {m} (h : DataRel Sg Φ f F p m) :
    ChainAt Sg Φ f F p m := by
  induction h with
  | blocked l r =>
      intro d second
      cases second with
      | blocked _ r' => exact .blocked l r'
      | value _ _ _ _ rb _ _ _ _ => exact (r.no_value rb.1 trivial).elim
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ea eb ra rb _ one _ ih =>
      intro d second
      cases second with
      | blocked l _ => exact (l.no_value rb.1 trivial).elim
      | value member' ctor' _ ed rb' rd fields _ two =>
          rw [member] at member'
          cases member'
          have same := Reduces.unique rb rb' trivial trivial
          injection same with _ _ ctorSame _ argsSame
          subst ctorSame argsSame
          rw [ctor] at ctor'
          cases ctor'
          have inside : Inside F [] C.args :=
            ⟨M, List.mem_of_getElem? member, C, List.mem_of_getElem? ctor, rfl⟩
          exact .value member ctor ea ed ra rd (ih [] _ _ inside .root .root fields) one two
  | done =>
      intro _ _ _ _ _ _ second
      cases second
      exact .done
  | @ordinary k t rest l m x y s s' e _ ih =>
      intro before r s'' inside first second chained
      cases chained with
      | ordinary e' tail =>
          have rest' := ih _ _ _ inside.next (first.ordinary (k := k) e) (second.ordinary e') tail
          obtain ⟨M, inM, C, inC, shape⟩ := inside
          have d : Declared F (before.filterMap Arg.ordinary?) t := .ordinary inM inC shape
          have passed := covered_ordinary inM inC shape
          obtain ⟨w, w', reach⟩ := first
          obtain ⟨v, v', back⟩ := At.flipFrom law.coherent passed ⟨w, w', reach⟩
          obtain ⟨i, eq⟩ := law.coherent.equal _ _ _ _ _ _ d reach
          have same := law.coherent.swap _ _ _ _ _ _ _ _ _ d reach back
          have moved := (same ▸ e' : El Sg (Φ (t.subst l)) (t.subst m) _ _)
          exact .ordinary ((law.coherent.per _ _ _ _ _ _ d reach).chain e
            (moved.convert (.symm eq))) rest'
  | @recursive k tele j ix rest l m x y s s' _ typed _ ihChild ihRest =>
      intro before r s'' inside first second chained
      cases chained with
      | recursive child' typed' tail =>
          have rest' := ihRest _ _ _ inside.next (first.recursive (k := k)) second.recursive tail
          obtain ⟨M, inM, C, inC, shape⟩ := inside
          have passed := covered_ordinary inM inC shape
          have here := law.child inM inC shape first
          refine .recursive (fun z z' c c' h => ?_) ?_ rest'
          · obtain ⟨d, one, two⟩ := Tele.through law.coherent _ _ _ _ _ passed
              (covered_domains inM inC shape) first second _ _ _ _ h
            obtain ⟨eq, N, member, spines⟩ := here.2 z z c d one
            have moved := DataRel.reindex law member (child' z z' d c' two)
              (spines.flip law.coherent (covered_indices member)) (.symm eq)
            exact ihChild z z c d one _ moved
          · have back := Judg.symm here.1
            exact ⟨typed.1, .conv typed'.2.1 back,
              .trans typed.2.2.1 (.convEq typed'.2.2.1 back), trivial⟩

/-! ## the semantic type of a member -/

/-- **a member of a lawful family satisfies the laws.** -/
theorem data_per (law : Lawful Sg Φ f F p) (j : Nat) (ix : Tm) :
    Per Sg (.data f j p ix) (dataSem Sg Φ f F p j ix) where
  symm h := DataRel.flip law h
  trans h k := DataRel.chain law h _ k
  expand := by
    intro x y z typed red h
    cases h with
    | blocked l r => exact .blocked (l.expand red.1) r
    | value member ctor ea eb ra rb fields one two =>
        exact .value member ctor ea eb (red.trans ra) rb fields one two

end LambdaP.Full.Open
