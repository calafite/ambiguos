/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Interpretation

/-!
# the tree condition for plain families

a plain family has no parameters and no indices, its ordinary fields are literals and its
recursive fields have no binders. such families cover enumerations, the natural numbers and
lists or trees of literals. for them every related pair of elements evaluates to one canonical
tree, and that tree has a single spelling in the prefix, because the parameters are empty. this
discharges the tree condition of atomic tables over literals and plain families. the general
case with parameters, indices and nested families is not treated here.
-/

namespace LambdaP.Full
variable {S U : Signature} {Γ : Ctx} {f j c : Nat} {p a ix T : Tm} {F : Family} {M : Member} {C : Ctor}

/-- an argument which keeps its value: a literal, or a recursive field without binders. -/
def Arg.Plain : Arg → Prop
  | .ordinary kept t => kept = true ∧ t = .litTy
  | .recursive kept tele _ indices => kept = true ∧ tele = [] ∧ indices = .nil

/-- a family without parameters or indices, whose fields are literals or recursive occurrences. -/
def Family.Plain (F : Family) : Prop :=
  F.params = [] ∧ ∀ M ∈ F.members, M.indices = [] ∧
    ∀ C ∈ M.ctors, C.result = .nil ∧ ∀ a ∈ C.args, a.Plain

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
  | .fields args l _ s s' => (∀ a ∈ args, a.Plain) → ∀ k, ∃ us v, Red S .deep s us ∧
      Red S .deep s' us ∧ Canonical U true us v ∧
      (∀ base, Judg U [] (.fields us (entries f F.params.length k args) base)) ∧
      (∀ base, Judg S [] (.fieldsEqual s us (entries f F.params.length k args) base)) ∧
      ∀ r', DataRel S (meaningOf S R) f F .nil (.fields args l r' s us)


variable {f : Nat}

/-- **reading**: related elements of a plain family evaluate to one canonical tree of the prefix. -/
theorem DataRel.read (ext : Extends U S) (foundU : U.families f = some F) (chk : F.Checked U)
    (plainF : F.Plain) {m} (h : DataRel S (meaningOf S R) f F .nil m) : ReadClaim U S R f F m := by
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
    obtain ⟨us, v, d1, d2, cu, tU, eS, rl⟩ := ihf hC.2 0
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
    have head : (Arg.ordinary k t).Plain := plain _ (List.mem_cons_self ..)
    obtain ⟨rfl, rfl⟩ := head
    obtain ⟨tx, ty, eq, rel⟩ := el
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
  | @recursive k tele j indices rest l r x y s s' child typed tail ihc ihr =>
    intro plain k'
    have head : (Arg.recursive k tele j indices).Plain := plain _ (List.mem_cons_self ..)
    obtain ⟨rfl, rfl, rfl⟩ := head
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


/-- a related pair at a plain member reads as one canonical tree of the prefix. -/
theorem Related.plainRead {y y'} (ext : Extends U S) (ih : Interprets U S R)
    (foundU : U.families f = some F) (chk : F.Checked U) (plainF : F.Plain)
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
  obtain ⟨-, u, w, dy, dy', cu, tu, eu, ru⟩ := DataRel.read ext foundU chk plainF rel
  exact ⟨u, w, dy, dy', cu, tu, CheckedPair.related ⟨h.checked.left, tu.extend ext, eu⟩ m ru⟩


/-- every argument type converts, in its preceding context, to the literals or to a member of a
plain family. -/
def PlainArgs (U : Signature) (Γ : Ctx) (ts : List Tm) : Prop :=
  ∀ before A after, ts = before ++ A :: after →
    Judg U (before.reverse ++ Γ) (.equal A .litTy (.sort 0)) ∨
    ∃ f F j, U.families f = some F ∧ F.Plain ∧ (∃ M, F.members[j]? = some M) ∧
      Judg U (before.reverse ++ Γ) (.equal A (.data f j .nil .nil) (.sort F.level))

variable {a b c : Tm} {σ τ : Sub} {ts : List Tm}

/-- plain arguments have one canonical spelling in the prefix. -/
theorem PlainArgs.read (ext : Extends U S) (sig : Ordered U)
    (plain : ∀ f F, U.families f = some F → F.Plain) (h : PlainArgs U Γ ts)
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
        obtain ⟨u, w₀, dy, dz, cu, tu, ru⟩ :=
          Related.plainRead ext ih foundF (sig.checked.family foundF) plainF member
            (l'.symm.trans r')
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
theorem FirstOrder.plain (h : FirstOrder U Γ A) (sig : Ordered U) (wf : Formed U Γ)
    (plain : ∀ f F, U.families f = some F → F.Plain) :
    Judg U Γ (.equal A .litTy (.sort 0)) ∨
    ∃ f F j, U.families f = some F ∧ F.Plain ∧ (∃ M, F.members[j]? = some M) ∧
      Judg U Γ (.equal A (.data f j .nil .nil) (.sort F.level)) := by
  rcases h 1 with eq | ⟨f, F, j, M, p, ix, foundF, member, eq, _⟩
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
    PlainArgs.read ext sig plain (h.plainArgs sig plain) ih (h.telescope ext ih)
      (.nil (τ := blank)) .empty args
  exact ⟨t, t, t, w, cu, dt, l, r, cs, cs, fun z e tz => (unique z e tz).symm ▸ rel⟩

end LambdaP.Full
