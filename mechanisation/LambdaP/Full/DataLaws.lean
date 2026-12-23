/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Families

/-!
# equivalence laws for the relation of a family

the relation is symmetric, transitive, closed under typed head expansion and
preserves realisers, given the laws of the semantic types which the family
reaches.
-/

namespace LambdaP.Full

variable {Sg : Signature} {run : Runtime} {Φ : Tm → Sem} {f : Nat} {F : Family} {p : Tm}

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
def DataMode.Flip (Sg : Signature) (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) :
    DataMode → Prop
  | .value j ix a b => DataRel Sg Φ f F p (.value j ix b a)
  | .fields args l r s s' => Reached Sg Φ F (p.spineSub blank) args l r →
      DataRel Sg Φ f F p (.fields args r l s' s)

/-- what is known about a family in order to prove the laws of its relation. -/
structure Lawful (Sg : Signature) (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) : Prop where
  coherent : Coherent Sg Φ F (p.spineSub blank)
  children : Children Sg Φ f F p

/-- the indices of a member form a covered telescope. -/
theorem covered_indices {j : Nat} {M : Member} (member : F.members[j]? = some M) : Covered F M.indices :=
  fun _ _ _ split => .index (List.mem_of_getElem? member) split

/-- **a related pair moves along related indices.** -/
theorem DataRel.reindex (law : Lawful Sg Φ f F p) {j : Nat} {M : Member} {ix ix' a b}
    (member : F.members[j]? = some M)
    (h : DataRel Sg Φ f F p (.value j ix a b))
    (spines : Spines Sg Φ M.indices (p.spineSub blank) ix ix')
    (eq : Equal Sg (.data f j p ix) (.data f j p ix') (.sort F.level)) :
    DataRel Sg Φ f F p (.value j ix' a b) := by
  cases h with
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

/-- the domains of a recursive field stay covered after its ordinary context. -/
theorem covered_domains {M C before k tele j ix rest} (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k tele j ix :: rest) :
    CoveredAfter F (before.filterMap Arg.ordinary?) (tele.map Prod.snd) :=
  fun earlier t later split =>
    covered_domain inM inC shape _ t later (by rw [split, List.append_assoc])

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
    m.Flip Sg Φ f F p := by
  induction h with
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

/-- the arguments of a constructor, split after those already passed. -/
def Inside (F : Family) (before args : List Arg) : Prop :=
  ∃ M ∈ F.members, ∃ C ∈ M.ctors, C.args = before ++ args

/-- passing one argument. -/
theorem Inside.next {before arg args} (h : Inside F before (arg :: args)) :
    Inside F (before ++ [arg]) args := by
  obtain ⟨M, inM, C, inC, shape⟩ := h
  exact ⟨M, inM, C, inC, by rw [shape, List.append_assoc]; rfl⟩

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
def DataMode.Chain (Sg : Signature) (Φ : Tm → Sem) (f : Nat) (F : Family) (p : Tm) :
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
    m.Chain Sg Φ f F p := by
  induction h with
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ea eb ra rb _ one _ ih =>
      intro d second
      cases second with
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

/-! ## realisers -/

/-- a realiser of a member moves along related indices. -/
theorem DataReal.reindex {j ix ix' a v} (h : DataReal Sg run Φ f F p (.value j ix a v))
    (eq : Equal Sg (.data f j p ix) (.data f j p ix') (.sort F.level)) :
    DataReal Sg run Φ f F p (.value j ix' a v) := by
  cases h with
  | value member ctor red fields => exact .value member ctor (red.convert eq) fields

/-- the invariant of transport of realisers. -/
def RealMode.Carry (Sg : Signature) (run : Runtime) (Φ : Tm → Sem) (f : Nat) (F : Family)
    (p : Tm) : RealMode → Prop
  | .value j ix a v => ∀ b, DataRel Sg Φ f F p (.value j ix a b) →
      DataReal Sg run Φ f F p (.value j ix b v)
  | .fields args l s v => ∀ before r s', Inside F before args →
      At Sg Φ (p.spineSub blank) (before.filterMap Arg.ordinary?) l r →
        DataRel Sg Φ f F p (.fields args l r s s') →
        DataReal Sg run Φ f F p (.fields args r s' v)
  | .function tele l j ix x v => ∀ seen r y, Covered F seen →
      CoveredAfter F seen (tele.map Prod.snd) → At Sg Φ (p.spineSub blank) seen l r →
      (∀ z z' c c', Tele Sg Φ (tele.map Prod.snd) l r z z' c c' →
        DataRel Sg Φ f F p (.value j (ix.subst c)
          (apps x (tele.map Prod.fst) z) (apps y (tele.map Prod.fst) z'))) →
      (∀ z z' c c', Tele Sg Φ (tele.map Prod.snd) l r z z' c c' →
        Equal Sg (.data f j p (ix.subst c)) (.data f j p (ix.subst c')) (.sort F.level)) →
      DataReal Sg run Φ f F p (.function tele r j ix y v)

/-- **related terms have the same realisers.** -/
theorem DataReal.carry (law : Lawful Sg Φ f F p) {m} (h : DataReal Sg run Φ f F p m) :
    m.Carry Sg run Φ f F p := by
  induction h with
  | @value j ix a c C M p₁ a₁ v member ctor red _ ih =>
      intro b related
      cases related with
      | value member' ctor' _ _ ra rb fields _ _ =>
          rw [member] at member'
          cases member'
          have same := Reduces.unique red ra trivial trivial
          injection same with _ _ ctorSame _ argsSame
          subst ctorSame argsSame
          rw [ctor] at ctor'
          cases ctor'
          have inside : Inside F [] C.args :=
            ⟨M, List.mem_of_getElem? member, C, List.mem_of_getElem? ctor, rfl⟩
          exact .value member ctor rb (ih [] _ _ inside .root fields)
  | done =>
      intro _ _ _ _ _ related
      cases related
      exact .done
  | @kept t rest l x s w v e real _ ih =>
      intro before r s' inside reach related
      cases related with
      | ordinary e' tail =>
          have rest' := ih _ _ _ inside.next (reach.ordinary (k := true) e') tail
          obtain ⟨M, inM, C, inC, shape⟩ := inside
          have d : Declared F (before.filterMap Arg.ordinary?) t := .ordinary inM inC shape
          have passed := covered_ordinary inM inC shape
          obtain ⟨u, u', there⟩ := reach
          obtain ⟨q, q', back⟩ := At.flipFrom law.coherent passed ⟨u, u', there⟩
          have same := law.coherent.swap _ _ _ _ _ _ _ _ _ d there back
          have pair := law.coherent.per _ _ _ _ _ _ d there
          have other := law.coherent.flipEl d ⟨u, u', there⟩ ⟨q, q', back⟩ e'
          have self := other.2.2.2
          refine .kept ?_ (same.symm ▸ pair.real e'.2.2.2 real) rest'
          have law' := law.coherent.per _ _ _ _ _ _ d back
          exact law'.left other
  | @dropped t rest l x s v e _ ih =>
      intro before r s' inside reach related
      cases related with
      | ordinary e' tail =>
          have rest' := ih _ _ _ inside.next (reach.ordinary (k := false) e') tail
          obtain ⟨M, inM, C, inC, shape⟩ := inside
          have d : Declared F (before.filterMap Arg.ordinary?) t := .ordinary inM inC shape
          have passed := covered_ordinary inM inC shape
          obtain ⟨u, u', there⟩ := reach
          obtain ⟨q, q', back⟩ := At.flipFrom law.coherent passed ⟨u, u', there⟩
          have other := law.coherent.flipEl d ⟨u, u', there⟩ ⟨q, q', back⟩ e'
          exact .dropped ((law.coherent.per _ _ _ _ _ _ d back).left other) rest'
  | @keptRec tele j ix rest l x s w v _ _ ihChild ih =>
      intro before r s' inside reach related
      cases related with
      | recursive child typed tail =>
          have rest' := ih _ _ _ inside.next (reach.recursive (k := true)) tail
          obtain ⟨M, inM, C, inC, shape⟩ := inside
          have here := law.child inM inC shape reach
          exact .keptRec (ihChild _ _ _ (covered_ordinary inM inC shape)
            (covered_domains inM inC shape) reach child
            (fun z z' c c' h => (here.2 z z' c c' h).1)) rest'
  | @droppedRec tele j ix rest l x s v _ ih =>
      intro before r s' inside reach related
      cases related with
      | recursive _ _ tail =>
          exact .droppedRec (ih _ _ _ inside.next (reach.recursive (k := false)) tail)
  | @child l j ix x v _ ih =>
      intro seen r y _ _ _ related equal
      have one := related .nil .nil l r .nil
      exact .child (DataReal.reindex (ih _ one) (equal .nil .nil l r .nil))
  | @keptArg t rest l j ix x env body _ ih =>
      intro seen r y passed covered reach related equal
      have d := covered.head
      obtain ⟨u, u', there⟩ := reach
      obtain ⟨q, q', back⟩ := At.flipFrom law.coherent passed ⟨u, u', there⟩
      have same := law.coherent.swap _ _ _ _ _ _ _ _ _ d there back
      have pair := law.coherent.per _ _ _ _ _ _ d there
      refine .keptArg fun z w e real steps unfoldings value run' => ?_
      have e' := law.coherent.flipEl d ⟨q, q', back⟩ ⟨u, u', there⟩ e
      have self : El Sg (Φ (t.subst l)) (t.subst l) z z := pair.left e'
      refine ih z w self (same ▸ real) steps unfoldings value run' _ _ _ (passed.snoc d)
        covered.tail (At.snoc ⟨u, u', there⟩ e') ?_ ?_
      · intro zs zs' c c' h
        exact related _ _ _ _ (.cons e' h)
      · intro zs zs' c c' h
        exact equal _ _ _ _ (.cons e' h)
  | @droppedArg t rest l j ix x v _ ih =>
      intro seen r y passed covered reach related equal
      have d := covered.head
      obtain ⟨u, u', there⟩ := reach
      obtain ⟨q, q', back⟩ := At.flipFrom law.coherent passed ⟨u, u', there⟩
      have pair := law.coherent.per _ _ _ _ _ _ d there
      refine .droppedArg fun z e => ?_
      have e' := law.coherent.flipEl d ⟨q, q', back⟩ ⟨u, u', there⟩ e
      have self : El Sg (Φ (t.subst l)) (t.subst l) z z := pair.left e'
      refine ih z self _ _ _ (passed.snoc d) covered.tail (At.snoc ⟨u, u', there⟩ e') ?_ ?_
      · intro zs zs' c c' h
        exact related _ _ _ _ (.cons e' h)
      · intro zs zs' c c' h
        exact equal _ _ _ _ (.cons e' h)

/-! ## the semantic type of a member -/

/-- **a member of a lawful family satisfies the laws.** -/
theorem data_per (law : Lawful Sg Φ f F p) (j : Nat) (ix : Tm) :
    Per Sg (.data f j p ix) (dataSem Sg run Φ f F p j ix) where
  symm h := DataRel.flip law h
  trans h k := DataRel.chain law h _ k
  expand := by
    intro x y z typed red h
    cases h with
    | value member ctor ea eb ra rb fields one two =>
        exact .value member ctor ea eb (red.trans ra) rb fields one two
  real := by
    intro x y v h w
    exact DataReal.carry law w _ h

end LambdaP.Full
