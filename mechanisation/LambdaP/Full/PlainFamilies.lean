/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Interpretation

/-!
# the tree condition for plain families

a plain family has no parameters and no indices, its ordinary fields are literals and its
recursive fields have no binders. a field may also be a member of an earlier plain family.
such families cover enumerations, the natural numbers, records of them and lists or trees of
literals. for them every related pair of elements evaluates to one canonical tree, and that tree
has a single spelling in the prefix, because the parameters are empty. this discharges the tree
condition of atomic tables over literals and plain families. the general case with parameters,
indices or other kinds of fields is not treated here.
-/

namespace LambdaP.Full
variable {S U : Signature} {Γ : Ctx} {f j c : Nat} {p a ix T : Tm} {F : Family} {M : Member} {C : Ctor}

/-- an argument which keeps its value: a literal or a member of a plain family without
parameters and indices, or a recursive field without binders. -/
def Arg.Plain : Arg → Prop
  | .ordinary kept t => kept = true ∧ (t = .litTy ∨ ∃ g j, t = .data g j .nil .nil)
  | .recursive kept tele _ indices => kept = true ∧ tele = [] ∧ indices = .nil

/-- a family without parameters or indices, whose fields are literals, members of other
plain families or recursive occurrences. -/
def Family.Plain (F : Family) : Prop :=
  F.params = [] ∧ ∀ M ∈ F.members, M.indices = [] ∧
    ∀ C ∈ M.ctors, C.result = .nil ∧ ∀ a ∈ C.args, a.Plain

/-- an argument of a direct family: a closed type under any mark, or a recursive field without
binders and with empty indices. -/
def Arg.Direct : Arg → Prop
  | .ordinary _ t => t.Scoped 0
  | .recursive _ tele _ indices => tele = [] ∧ indices = .nil

/-- a family without parameters or indices, whose fields have closed types or are direct
recursive occurrences. any field may be omitted. -/
def Family.Direct (F : Family) : Prop :=
  F.params = [] ∧ ∀ M ∈ F.members, M.indices = [] ∧
    ∀ C ∈ M.ctors, C.result = .nil ∧ ∀ a ∈ C.args, a.Direct

/-- a plain argument is direct. -/
theorem Arg.Plain.direct {a : Arg} (h : a.Plain) : a.Direct := by
  cases a with
  | ordinary k t =>
    obtain ⟨_, rfl | ⟨g, j, rfl⟩⟩ := h
    · trivial
    · exact ⟨trivial, trivial⟩
  | recursive k tele j ix => exact h.2

/-- a plain family is direct. -/
theorem Family.Plain.direct {F : Family} (h : F.Plain) : F.Direct :=
  ⟨h.1, fun M m => ⟨(h.2 M m).1, fun C c => ⟨((h.2 M m).2 C c).1,
    fun a g => (((h.2 M m).2 C c).2 a g).direct⟩⟩⟩

/-- an argument of a shallow family: any ordinary field, or a recursive field without binders and
with empty indices. -/
def Arg.Shallow : Arg → Prop
  | .ordinary _ _ => True
  | .recursive _ tele _ indices => tele = [] ∧ indices = .nil

/-- a family with arbitrary parameters and no indices, whose ordinary fields have any type
(depending on the parameters and earlier fields) and any mark, and whose recursive fields have no
binders. -/
def Family.Shallow (F : Family) : Prop :=
  ∀ M ∈ F.members, M.indices = [] ∧ ∀ C ∈ M.ctors, C.result = .nil ∧ ∀ a ∈ C.args, a.Shallow

/-- a direct argument is shallow. -/
theorem Arg.Direct.shallow {a : Arg} (h : a.Direct) : a.Shallow := by
  cases a with
  | ordinary k t => trivial
  | recursive k tele j ix => exact h

/-- a direct family is shallow. -/
theorem Family.Direct.shallow {F : Family} (h : F.Direct) : F.Shallow :=
  fun M m => ⟨(h.2 M m).1, fun C c => ⟨((h.2 M m).2 C c).1,
    fun a g => (((h.2 M m).2 C c).2 a g).shallow⟩⟩

/-- a plain family is shallow. -/
theorem Family.Plain.shallow {F : Family} (h : F.Plain) : F.Shallow := h.direct.shallow

/-- an argument of a flat family: any ordinary field, or a recursive field without binders. its
indices are arbitrary. -/
def Arg.Flat : Arg → Prop
  | .ordinary _ _ => True
  | .recursive _ tele _ _ => tele = []

/-- a family whose recursive fields have no binders. parameters, indices, constructor results and
field types are arbitrary, and every field may be omitted. -/
def Family.Flat (F : Family) : Prop :=
  ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ a ∈ C.args, a.Flat

/-- a shallow family is flat. -/
theorem Family.Shallow.flat {F : Family} (h : F.Shallow) : F.Flat :=
  fun M m C c a g => by
    cases a with
    | ordinary k t => trivial
    | recursive k tele j ix => exact (((h M m).2 C c).2 _ g).1

/-- a canonical tree of a prefix is canonical in every extension. -/
theorem Canonical.extend {k a v} (h : Canonical U k a v) (ext : Extends U S) : Canonical S k a v := by
  induction h with
  | lit => exact .lit
  | con found mem ctor kept sc sp _ ih => exact .con (ext.families found) mem ctor kept sc sp ih
  | nil => exact .nil
  | cons _ _ ih it => exact .cons ih it

/-- the parameters and fields of a typed constructor, read through any conversion. -/
theorem Judg.conInv (h : Judg S Γ (.typed (.con f j c p a) T)) (found : S.families f = some F)
    (member : F.members[j]? = some M) (ctor : M.ctors[c]? = some C) :
    Judg S Γ (.fields p (bound F.params) blank) ∧
      Judg S Γ (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank)) := by
  generalize shape : Form.typed (.con f j c p a) T = J at h
  induction h generalizing T <;> cases shape
  case con =>
    rename_i hfam hmem hctor hdp _ hda _ _ _
    rw [found] at hfam; cases hfam
    rw [member] at hmem; cases hmem
    rw [ctor] at hctor; cases hctor
    exact ⟨hdp, hda⟩
  case conv => solve_by_elim

/-- the parameters and indices of a typed member, read through any conversion. -/
theorem Judg.dataInv (h : Judg S Γ (.typed (.data f j p ix) T)) (found : S.families f = some F)
    (member : F.members[j]? = some M) :
    Judg S Γ (.fields p (bound F.params) blank) ∧
      Judg S Γ (.fields ix (bound M.indices) (p.spineSub blank)) := by
  generalize shape : Form.typed (.data f j p ix) T = J at h
  induction h generalizing T <;> cases shape
  case data =>
    rename_i hfam hmem hdp _ hdix _
    rw [found] at hfam; cases hfam
    rw [member] at hmem; cases hmem
    exact ⟨hdp, hdix⟩
  case conv => solve_by_elim

/-- a spine typed over no entries is empty. -/
theorem Judg.fields_nil {s b} (h : Judg S Γ (.fields s [] b)) : s = .nil := by
  cases h; rfl

/-- a typed term or spine of the judgement form which a runtime value decorates. -/
def Typable (U : Signature) : Bool → Tm → Prop
  | false, z => ∃ T, Judg U [] (.typed z T)
  | true, a => ∃ es b, Judg U [] (.fields a es b)

/-- the shape of a canonical constructor tree. -/
theorem Canonical.con_inv {k z t v} (h : Canonical U k z (.con t v)) :
    ∃ f F j M c C p a, U.families f = some F ∧ F.members[j]? = some M ∧ M.ctors[c]? = some C ∧
      (∀ field ∈ C.args, field.kept = true) ∧ p.Scoped 0 ∧ p.IsSpine ∧ Canonical U true a v ∧
      z = .con f j c p a ∧ tag f j c = t ∧ k = false := by
  generalize hw : Val.con t v = w at h
  cases h with
  | lit => cases hw
  | con found member ctor kept sc sp tup =>
    cases hw
    exact ⟨_, _, _, _, _, _, _, _, found, member, ctor, kept, sc, sp, tup, rfl, rfl, rfl⟩
  | nil => cases hw
  | cons => cases hw

/-- typed canonical trees with one runtime value are equal when all families are plain. -/
theorem Canonical.plain_unique (plain : ∀ f F, U.families f = some F → F.Plain)
    {k z w} (h : Canonical U k z w) :
    ∀ {z'}, Canonical U k z' w → Typable U k z → Typable U k z' → z = z' := by
  induction h with
  | lit => intro z' h' _ _; cases h'; rfl
  | @con f F j M c C p a v found member ctor kept sc sp tuple ih =>
    intro z' h' tz tz'
    obtain ⟨f', F', j', M', c', C', p', a', found', member', ctor', kept', sc', sp', tuple', rfl, tg, -⟩ :=
      h'.con_inv
    obtain ⟨rfl, rfl, rfl⟩ := tag_inj tg
    rw [found] at found'; cases found'
    rw [member] at member'; cases member'
    rw [ctor] at ctor'; cases ctor'
    obtain ⟨T, d⟩ := tz
    obtain ⟨T', d'⟩ := tz'
    obtain ⟨dp, da⟩ := d.conInv found member ctor
    obtain ⟨dp', da'⟩ := d'.conInv found member ctor
    have hp := (plain _ _ found).1
    rw [hp] at dp dp'
    have e := dp.fields_nil
    have e' := dp'.fields_nil
    rw [e, e', ih tuple' ⟨_, _, da⟩ ⟨_, _, da'⟩]
  | nil => intro z' h' _ _; cases h'; rfl
  | cons _ _ ihh iht =>
    intro z' h' tz tz'
    cases h' with
    | cons hh' ht' =>
      obtain ⟨es, b, d⟩ := tz
      obtain ⟨es', b', d'⟩ := tz'
      cases d with
      | cons x rest => 
        cases d' with
        | cons x' rest' =>
          rw [ihh hh' ⟨_, x⟩ ⟨_, x'⟩, iht ht' ⟨_, _, rest⟩ ⟨_, _, rest'⟩]


variable {R : Runtime}

/-- a plain argument is retained. -/
theorem Arg.Plain.kept {a : Arg} (h : a.Plain) : a.kept = true := by
  cases a with
  | ordinary k t => exact h.1
  | recursive k tele j ix => exact h.1

/-- a related pair at a plain member reads as one canonical tree of the prefix. -/
def ReadsAt (U S : Signature) (R : Runtime) (g j : Nat) : Prop :=
  ∀ y y', Related S R (.data g j .nil .nil) y y' →
    ∃ u w, Red S .deep y u ∧ Red S .deep y' u ∧ Canonical U false u w ∧
      Typed U u (.data g j .nil .nil) ∧ Related S R (.data g j .nil .nil) y u

/-- a field whose nested plain type can be read. -/
def Arg.Reads (U S : Signature) (R : Runtime) : Arg → Prop
  | .ordinary _ t => ∀ g j, t = .data g j .nil .nil → ReadsAt U S R g j
  | .recursive _ _ _ _ => True

/-- reading is kept in every extension of the prefix. -/
theorem ReadsAt.extend {U' g j} (h : ReadsAt U S R g j) (ext : Extends U U') :
    ReadsAt U' S R g j := by
  intro y y' rel
  obtain ⟨u, w, dy, dy', cu, tu, ru⟩ := h y y' rel
  exact ⟨u, w, dy, dy', cu.extend ext, tu.extend ext, ru⟩

/-- a semantic test at the chosen interpretation is a related pair. -/
theorem El.related {A x y : Tm} (h : El S (meaningOf S R A) A x y) : Related S R A x y := by
  by_cases hm : ∃ T, ∃ i, Meaning S R i A T
  · obtain ⟨T, i, m⟩ := hm
    rw [Interp.chosen m] at h
    exact ⟨i, T, m, h⟩
  · unfold meaningOf at h
    rw [dite_eq_right hm] at h
    exact h.2.2.2.elim

/-- a typed member names a family and a member of it. -/
theorem Judg.dataHead (h : Judg S Γ (.typed (.data f j p ix) T)) :
    ∃ F M, S.families f = some F ∧ F.members[j]? = some M := by
  generalize shape : Form.typed (.data f j p ix) T = J at h
  induction h generalizing T <;> cases shape
  case data =>
    rename_i hfam hmem _ _ _ _
    exact ⟨_, _, hfam, hmem⟩
  case conv => solve_by_elim

/-- no indices means the index spines are empty. -/
theorem Spines.nil_eq {Φ : Tm → Sem} {b a a'} (h : Spines S Φ [] b a a') : a = .nil ∧ a' = .nil := by
  obtain ⟨l, r, t⟩ := h
  cases t
  exact ⟨rfl, rfl⟩

/-- no parameters means the parameter spines are empty. -/
theorem Judg.fieldsEqual_nil {ts s t b} (h : Judg S Γ (.fieldsEqual s t (bound ts) b)) (e : ts = []) :
    s = .nil ∧ t = .nil := by
  subst e
  cases h
  exact ⟨rfl, rfl⟩

/-- what the reading lemma proves at each mode of the relation. -/
def ReadClaim (U S : Signature) (R : Runtime) (f : Nat) (F : Family) : DataMode → Prop
  | .value j ix a b => ix = .nil ∧ ∃ u w, Red S .deep a u ∧ Red S .deep b u ∧
      Canonical U false u w ∧ Typed U u (.data f j .nil .nil) ∧
      Equal S a u (.data f j .nil .nil) ∧
      DataRel S (meaningOf S R) f F .nil (.value j .nil a u)
  | .fields args l _ s s' => (∀ a ∈ args, a.Plain ∧ a.Reads U S R) → ∀ k, ∃ us v, Red S .deep s us ∧
      Red S .deep s' us ∧ Canonical U true us v ∧
      (∀ base, Judg U [] (.fields us (entries f F.params.length k args) base)) ∧
      (∀ base, Judg S [] (.fieldsEqual s us (entries f F.params.length k args) base)) ∧
      ∀ r', DataRel S (meaningOf S R) f F .nil (.fields args l r' s us)


variable {f : Nat}

/-- **reading**: related elements of a plain family evaluate to one canonical tree of the prefix. -/
theorem DataRel.read (ext : Extends U S) (foundU : U.families f = some F) (chk : F.Checked U)
    (plainF : F.Plain) (nested : ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ a ∈ C.args, a.Reads U S R)
    {m} (h : DataRel S (meaningOf S R) f F .nil m) : ReadClaim U S R f F m := by
  have hp : F.params = [] := plainF.1
  have hl : F.params.length = 0 := by rw [hp]; rfl
  induction h with
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ep₁ ep₂ r₁ r₂ fields idx₁ idx₂ ihf =>
    have foundS : S.families f = some F := ext.families foundU
    have hM := plainF.2 M (List.mem_of_getElem? member)
    have hC := hM.2 C (List.mem_of_getElem? ctor)
    have hri : ∀ x, resultIndices f F C .nil x = .nil := by
      intro x
      simp [resultIndices, hC.1, Tm.subst]
    obtain ⟨hp₁, hp₁'⟩ := Judg.fieldsEqual_nil ep₁ hp
    obtain ⟨-, hp₂'⟩ := Judg.fieldsEqual_nil ep₂ hp
    subst hp₁' hp₂'
    have idx₀ := idx₁
    rw [hM.1] at idx₁
    have hix : ix = .nil := (Spines.nil_eq idx₁).2
    subst hix
    obtain ⟨us, v, d1, d2, cu, tU, eS, rl⟩ :=
      ihf (fun a ha => ⟨hC.2 a ha, nested M (List.mem_of_getElem? member) C
        (List.mem_of_getElem? ctor) a ha⟩) 0
    have nilU : Judg U [] (.fields .nil (bound F.params) blank) := by rw [hp]; exact .nil
    have nilS : Judg S [] (.fieldsEqual .nil .nil (bound F.params) blank) := by
      rw [hp]; exact .nilEq
    have noIx : ∀ {V : Signature}, Judg V [] (.fields .nil (bound M.indices) (Tm.spineSub .nil blank)) := by
      intro V
      rw [hM.1]; exact .nil
    have typedU : Typed U (.con f j c .nil us) (.data f j .nil .nil) := by
      have d := Judg.con foundU member ctor nilU (tU _)
        (by rw [hri]; exact chk.form foundU member nilU noIx)
      rwa [hri] at d
    have eqNode : Equal S (.con f j c .nil a₁) (.con f j c .nil us) (.data f j .nil .nil) := by
      have form : Judg S [] (.typed (.data f j .nil (resultIndices f F C .nil a₁)) (.sort F.level)) := by
        rw [hri]; exact (chk.extend ext).form foundS member (nilU.extend ext) noIx
      have d := Judg.conCong foundS member ctor nilS (eS _) form
      rwa [hri] at d
    refine ⟨rfl, .con f j c .nil us, .con (tag f j c) v, ?_, ?_, ?_, typedU, ?_, ?_⟩
    · exact r₁.1.deep (.deepCon d1)
    · exact r₂.1.deep (.deepCon d2)
    · exact .con foundU member ctor (fun field hf => (hC.2 field hf).kept) trivial trivial cu
    · exact .trans r₁.2.2 eqNode
    · refine .value member ctor ep₁ nilS r₁ (Reduces.refl (typedU.extend ext)) (rl _) idx₀ ?_
      rw [hM.1, hri]
      exact ⟨_, _, .nil⟩
  | done =>
    intro _ k
    exact ⟨.nil, .nil, .deepNil, .deepNil, .nil, fun _ => .nil, fun _ => .nilEq, fun _ => .done⟩
  | @ordinary k t rest l r x y s s' el tail ihr =>
    intro plain k'
    obtain ⟨⟨rfl, shape⟩, reads⟩ := plain _ (List.mem_cons_self ..)
    rcases shape with rfl | ⟨g, j', rfl⟩
    · obtain ⟨tx, ty, eq, rel⟩ := el
      simp only [Tm.subst] at tx ty eq rel
      rw [Interp.chosen (lit_meaning S R)] at rel
      obtain ⟨n, rx, ry⟩ := rel
      obtain ⟨us, v, d1, d2, cu, tU, eS, rl⟩ :=
        ihr (fun a ha => plain a (List.mem_cons_of_mem _ ha)) (k' + 1)
      refine ⟨.cons (.lit n) us, .pair (.lit n) v, .deepCons (rx.1.deep .deepLit) d1,
        .deepCons (ry.1.deep .deepLit) d2, .cons .lit cu, ?_, ?_, ?_⟩
      · intro base
        exact .cons .lit (tU _)
      · intro base
        exact .consEq rx.2.2 (eS _)
      · intro r'
        refine .ordinary ⟨tx, .lit, rx.2.2, ?_⟩ (rl _)
        simp only [Tm.subst]
        rw [Interp.chosen (lit_meaning S R)]
        exact ⟨n, rx, Reduces.refl .lit⟩
    · have el' : El S (meaningOf S R (.data g j' .nil .nil)) (.data g j' .nil .nil) x y := el
      obtain ⟨u, w, dx, dy, cu, tu, ru⟩ := reads g j' rfl _ _ el'.related
      obtain ⟨us, v, d1, d2, cs, tU, eS, rl⟩ :=
        ihr (fun a ha => plain a (List.mem_cons_of_mem _ ha)) (k' + 1)
      refine ⟨.cons u us, .pair w v, .deepCons dx d1, .deepCons dy d2, .cons cu cs, ?_, ?_, ?_⟩
      · intro base
        exact .cons tu (tU _)
      · intro base
        exact .consEq ru.checked.equal (eS _)
      · intro r'
        exact .ordinary ru.chosen (rl _)
  | @recursive k tele j indices rest l r x y s s' child typed tail ihc ihr =>
    intro plain k'
    obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := plain _ (List.mem_cons_self ..)
    obtain ⟨-, u, w, dx, dy, cu, tu, eu, relu⟩ := ihc .nil .nil l r .nil
    obtain ⟨us, v, d1, d2, cs, tU, eS, rl⟩ :=
      ihr (fun a ha => plain a (List.mem_cons_of_mem _ ha)) k'
    have ety : ∀ base, ((Arg.recursive true [] j Tm.nil).type f F.params.length k').subst base =
        .data f j .nil .nil := by
      intro base
      simp [Arg.type, pis, hl, varSpine, Tm.subst]
    refine ⟨.cons u us, .pair w v, .deepCons dx d1, .deepCons dy d2, .cons cu cs, ?_, ?_, ?_⟩
    · intro base
      exact .cons (by rw [ety]; exact tu) (tU _)
    · intro base
      exact .consEq (by rw [ety]; exact eu) (eS _)
    · intro r'
      refine .recursive ?_ ⟨typed.1, tu.extend ext, eu, trivial⟩ (rl r')
      intro z z' c c' w
      change Tele S _ [] l r' z z' c c' at w
      cases w
      exact relu


/-- a related pair at a plain member reads as one canonical tree of the prefix, given reading at
the families of its fields. -/
theorem Related.plainRead {y y'} (ext : Extends U S) (ih : Interprets U S R)
    (foundU : U.families f = some F) (chk : F.Checked U) (plainF : F.Plain)
    (nested : ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ a ∈ C.args, a.Reads U S R)
    (member : F.members[j]? = some M) (h : Related S R (.data f j .nil .nil) y y') :
    ∃ u w, Red S .deep y u ∧ Red S .deep y' u ∧ Canonical U false u w ∧
      Typed U u (.data f j .nil .nil) ∧ Related S R (.data f j .nil .nil) y u := by
  have hp : F.params = [] := plainF.1
  have hM := plainF.2 M (List.mem_of_getElem? member)
  obtain ⟨d⟩ := chk.presentation ext ih (ext.families foundU)
  have params : Parameters S R F .nil := by unfold Parameters; rw [hp]; exact .nil
  have indices : SpineAt S R (bound M.indices) (Tm.spineSub .nil blank) .nil .nil .nil := by
    rw [hM.1]; exact .nil
  have m := d.meaning member params indices
  have rel := (h.atMeaning m).2.2.2
  obtain ⟨-, u, w, dy, dy', cu, tu, eu, ru⟩ := DataRel.read ext foundU chk plainF nested rel
  exact ⟨u, w, dy, dy', cu, tu, CheckedPair.related ⟨h.checked.left, tu.extend ext, eu⟩ m ru⟩


/-- **reading at every plain member of the prefix**, by induction on the declarations: the
fields of a family only mention earlier families. -/
theorem Ordered.plainReads (sig : Ordered U) :
    ∀ {S : Signature} {R : Runtime}, Extends U S → Interprets U S R →
      (∀ f F, U.families f = some F → F.Plain) →
      ∀ g G j M, U.families g = some G → G.members[j]? = some M → ReadsAt U S R g j := by
  induction sig with
  | empty =>
    intro S R _ _ _ g G j M found
    cases found
  | @family V f F prev fresh chk ih =>
    intro S R ext ih' plain g G j M found member
    have e : Extends V (V.family f F) := Extends.family F fresh
    have ihV := ih (e.trans ext) (fun d => ih' (d.extend e)) fun g G h => plain g G (e.families h)
    by_cases hg : g = f
    · subst hg
      have same : (V.family g F).families g = some F := by simp [Signature.family, insertAt]
      rw [same] at found
      cases found
      intro y y' rel
      refine Related.plainRead ext ih' same (chk.extend e) (plain _ _ same) ?_ member rel
      intro M' hM C hC a ha
      cases a with
      | recursive => trivial
      | ordinary k t =>
        intro g' j' ht
        subst ht
        obtain ⟨before, after, split⟩ := List.append_of_mem ha
        obtain ⟨i, ty⟩ : ∃ i, Judg V ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse)
            (.typed (.data g' j' .nil .nil) (.sort i)) := by
          cases chk with
          | intro _ _ _ types _ => exact ⟨_, types _ _ (Declared.ordinary hM hC split)⟩
        obtain ⟨G', M'', hG', hM''⟩ := ty.dataHead
        exact (ihV g' G' j' M'' hG' hM'').extend e
    · have foundV : V.families g = some G := by
        simpa [Signature.family, insertAt, hg] using found
      exact (ihV g G j M foundV member).extend e
  | @operation V o p prev fresh check ih =>
    intro S R ext ih' plain g G j M found member
    have e : Extends V (V.operation o p) := Extends.operation p fresh
    exact (ih (e.trans ext) (fun d => ih' (d.extend e)) (fun g G h => plain g G (e.families h))
      g G j M found member).extend e
  | @define V g₀ A body prev fresh check ih =>
    intro S R ext ih' plain g G j M found member
    have e : Extends V (V.define g₀ A body) := Extends.define A body fresh
    exact (ih (e.trans ext) (fun d => ih' (d.extend e)) (fun g G h => plain g G (e.families h))
      g G j M found member).extend e
  | @higher V _ ks _ _ prev fresh _ _ ih =>
    intro S R ext ih' plain g G j M found member
    have e := Extends.higher ks fresh
    exact (ih (e.trans ext) (fun d => ih' (d.extend e)) (fun g G h => plain g G (e.families h))
      g G j M found member).extend e

/-- every argument type converts, in its preceding context, to the literals or to a member of a
plain family. -/
def PlainArgs (U : Signature) (Γ : Ctx) (ts : List Tm) : Prop :=
  ∀ before A after, ts = before ++ A :: after →
    Judg U (before.reverse ++ Γ) (.equal A .litTy (.sort 0)) ∨
    ∃ f F j, U.families f = some F ∧ F.Plain ∧ (∃ M, F.members[j]? = some M) ∧
      Judg U (before.reverse ++ Γ) (.equal A (.data f j .nil .nil) (.sort F.level))

variable {a b c : Tm} {σ τ : Sub} {ts : List Tm}

/-- plain arguments have one canonical spelling in the prefix. -/
theorem PlainArgs.read (ext : Extends U S)
    (plain : ∀ f F, U.families f = some F → F.Plain)
    (reads : ∀ g G j M, U.families g = some G → G.members[j]? = some M → ReadsAt U S R g j)
    (h : PlainArgs U Γ ts)
    (ih : Interprets U S R) (types : Telescope S R Γ ts) (base : Env S R Γ σ τ)
    (typed : SubTyped U τ Γ []) (args : SpineAt S R (bound ts) σ a b c) :
    ∃ t w, Canonical U true t w ∧ Canonical S true t w ∧
      Judg U [] (.fields t (bound ts) τ) ∧ Red S .deep b t ∧ Red S .deep c t ∧
      SpineAt S R (bound ts) σ a a t ∧
      ∀ z, Canonical U true z w → Judg U [] (.fields z (bound ts) τ) → z = t := by
  induction ts generalizing Γ σ τ a b c with
  | nil =>
    cases args
    refine ⟨_, _, .nil, .nil, .nil, .deepNil, .deepNil, .nil, ?_⟩
    intro z hz _
    cases hz
    rfl
  | cons A ts rest =>
    cases args with
    | @cons _ _ _ x y z _ _ _ l r tail =>
      obtain ⟨i, form, sem⟩ := types.head
      have h' : PlainArgs U (A :: Γ) ts := by
        intro before B after e
        have next := h (A :: before) B after (by rw [e]; rfl)
        rw [List.reverse_cons, List.append_assoc] at next
        exact next
      rcases (h [] _ _ rfl : _ ∨ _) with eq | ⟨f, F, j, foundF, plainF, ⟨M, member⟩, eq⟩
      · have m : Linked S R Γ (.sort 0) A .litTy := ih eq
        have ty := m base.left base
        have l' : Related S R .litTy x y := l.convert ty
        have r' : Related S R .litTy x z := r.convert ty
        obtain ⟨n, d, sy, sz⟩ := (l'.symm.trans r').literal
        have arg := (l'.trans d).convert ty.symm
        have lit : Typed U (.lit n) (A.subst τ) := .conv .lit (.symm (eq.subst typed))
        obtain ⟨t, w, cu, cs, dt, db, dc, rel, uniq⟩ :=
          rest h' types.tail (base.push ⟨i, form⟩ (sem base.left base) arg) (typed.cons lit) tail
        refine ⟨.cons (.lit n) t, _, .cons .lit cu, .cons .lit cs, .cons lit dt,
          .deepCons (sy.deep .deepLit) db, .deepCons (sz.deep .deepLit) dc,
          .cons arg.left arg rel, ?_⟩
        intro q hq tq
        cases hq with
        | cons head trail =>
          cases head
          cases tq with
          | cons _ tail' => rw [uniq _ trail tail']
      · have m : Linked S R Γ (.sort F.level) A (.data f j .nil .nil) := ih eq
        have ty := m base.left base
        have l' : Related S R (.data f j .nil .nil) x y := l.convert ty
        have r' : Related S R (.data f j .nil .nil) x z := r.convert ty
        obtain ⟨u, w₀, dy, dz, cu, tu, ru⟩ := reads f F j M foundF member _ _ (l'.symm.trans r')
        have arg := (l'.trans ru).convert ty.symm
        have hu : Typed U u (A.subst τ) := .conv tu (.symm (eq.subst typed))
        obtain ⟨t, w, cu', cs, dt, db, dc, rel, uniq⟩ :=
          rest h' types.tail (base.push ⟨i, form⟩ (sem base.left base) arg) (typed.cons hu) tail
        refine ⟨.cons u t, _, .cons cu cu', .cons (cu.extend ext) cs, .cons hu dt,
          .deepCons dy db, .deepCons dz dc, .cons arg.left arg rel, ?_⟩
        intro q hq tq
        cases hq with
        | cons head trail =>
          cases tq with
          | cons tq₀ tail' =>
            have same := Canonical.plain_unique plain head cu ⟨_, tq₀⟩ ⟨_, hu⟩
            subst same
            rw [uniq _ trail tail']


/-- the first step of a first order path in a plain signature is a literal or a bare plain
member, with empty parameters and indices. -/
theorem FirstOrderWith.plain {allFields : Bool} (h : FirstOrderWith U allFields Γ A) (sig : Ordered U) (wf : Formed U Γ)
    (plain : ∀ f F, U.families f = some F → F.Plain) :
    Judg U Γ (.equal A .litTy (.sort 0)) ∨
    ∃ f F j, U.families f = some F ∧ F.Plain ∧ (∃ M, F.members[j]? = some M) ∧
      Judg U Γ (.equal A (.data f j .nil .nil) (.sort F.level)) := by
  rcases h.step with eq | ⟨f, F, j, M, p, ix, foundF, member, eq, _⟩
  · exact .inl eq
  · right
    have plainF := plain f F foundF
    have hM := plainF.2 M (List.mem_of_getElem? member)
    obtain ⟨_, ty, _⟩ := eq.endpoints sig wf
    obtain ⟨dp, dix⟩ := ty.dataInv foundF member
    rw [plainF.1] at dp
    rw [hM.1] at dix
    have hp := dp.fields_nil
    have hix := dix.fields_nil
    subst hp hix
    exact ⟨f, F, j, foundF, plainF, ⟨M, member⟩, eq⟩

/-- the context before each argument of a checked primitive is formed. -/
theorem Primitive.Checked.formed {p : Primitive} (h : p.Checked U) :
    ∀ before t after, p.args = before ++ t :: after → Formed U before.reverse := by
  suffices ∀ n before t after, before.length = n → p.args = before ++ t :: after →
      Formed U before.reverse from fun before t after e => this _ before t after rfl e
  intro n
  induction n with
  | zero =>
    intro before t after hl _
    rw [List.length_eq_zero_iff.mp hl]
    exact .nil
  | succ n ih =>
    intro before t after hl e
    rcases List.eq_nil_or_concat before with rfl | ⟨before', t₀, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at e hl ⊢
      have e' : p.args = before' ++ t₀ :: (t :: after) := by simp [e]
      obtain ⟨i, d⟩ := (h.args before' t₀ (t :: after) e').1
      rw [List.reverse_append]
      exact .cons (ih before' t₀ (t :: after) (by simpa using hl) e') d

/-- the argument types of a primitive of a plain signature. -/
theorem Primitive.Checked.plainArgs {p : Primitive} (h : p.Checked U) (sig : Ordered U)
    (plain : ∀ f F, U.families f = some F → F.Plain) : PlainArgs U [] p.args := by
  intro before A after e
  rw [List.append_nil]
  exact (h.args before A after e).2.plain sig (h.formed before A after e) plain

/-- the tree condition for primitives over literals and plain families. -/
theorem Primitive.Checked.readPlain {p : Primitive} (h : p.Checked U) (sig : Ordered U)
    (ext : Extends U S) (ih : Interprets U S R)
    (plain : ∀ f F, U.families f = some F → F.Plain) : p.Reads U S R := by
  intro a b c args
  obtain ⟨t, w, cu, cs, dt, l, r, rel, unique⟩ :=
    PlainArgs.read ext plain (sig.plainReads ext ih plain) (h.plainArgs sig plain) ih
      (h.telescope ext ih)
      (.nil (τ := blank)) .empty args
  exact ⟨t, t, t, w, cu, dt, l, r, cs, cs, fun z e tz => (unique z e tz).symm ▸ rel⟩

end LambdaP.Full
