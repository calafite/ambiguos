/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Raw.Parallel

/-!
# confluence of raw reduction

the reduct of an eliminator respects reduction of its parts, every term has a complete development,
and so reduction is confluent and having a common reduct is an equivalence.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S : Signature}

/-! ## the reduct of an eliminator -/

/-- applications to a spine respect reduction. -/
theorem Par.apps {s s' : Tm} (hs : Par S s s') (sp : s.IsSpine) : ∀ {f f' : Tm} (ks : List Bool),
    Par S f f' → Par S (apps f ks s) (apps f' ks s') := by
  induction hs with
  | nil => intro f f' ks h; cases ks <;> exact h
  | cons one _ _ ih =>
    intro f f' ks h
    cases ks with
    | nil => exact ih sp [] (.app h one)
    | cons k ks => exact ih sp ks (.app h one)
  | _ => exact sp.elim

/-- abstractions over a substituted telescope respect reduction. -/
theorem Par.lams {σ τ : Sub} (h : ParSub S σ τ) {b b' : Tm} (hb : Par S b b') :
    ∀ (tele : List (Bool × Tm)) (t : Nat),
      Par S (lams (substTele σ t tele) b) (lams (substTele τ t tele) b')
  | [], _ => hb
  | (_, a) :: rest, t => .lam ((Par.rfl' a).subst (h.upN t)) (Par.lams h hb rest (t + 1))

/-- the substitution of a spine respects reduction. -/
theorem Par.spineSub {s s' : Tm} (hs : Par S s s') (sp : s.IsSpine) : ∀ {σ τ : Sub},
    ParSub S σ τ → ParSub S (s.spineSub σ) (s'.spineSub τ) := by
  induction hs with
  | nil => exact fun h => h
  | cons one _ _ ih => exact fun h => ih sp (.cons one h)
  | _ => exact sp.elim

/-- the substitution of a field spine respects reduction. -/
theorem Par.fieldSub {s s' : Tm} (hs : Par S s s') (sp : s.IsSpine) :
    ∀ (es : List Entry) {σ τ : Sub}, ParSub S σ τ → ParSub S (fieldSub es s σ) (fieldSub es s' τ) := by
  induction hs with
  | nil => intro es σ τ h; cases es <;> exact h
  | cons one _ _ ih =>
    intro es σ τ h
    cases es with
    | nil => exact h
    | cons e es =>
      refine ih sp es ?_
      split
      · exact .cons one h
      · exact h
  | _ => exact sp.elim

/-- a field read at a position respects reduction. -/
theorem Par.getD {s s' : Tm} (hs : Par S s s') (sp : s.IsSpine) (n : Nat) :
    Par S ((s.get n).getD .nil) ((s'.get n).getD .nil) := by
  induction hs generalizing n with
  | nil => exact .nil
  | cons one _ _ ih =>
    cases n with
    | zero => exact one
    | succ n => exact ih sp n
  | _ => exact sp.elim

/-- the recursion hypotheses of a computation step respect reduction. -/
theorem Par.hypotheses (f : Nat) {p p' ms ms' hs hs' a a' : Tm} {b b' : Sub} (hp : Par S p p')
    (hms : Par S ms ms') (hhs : Par S hs hs') (hb : ParSub S b b') (ha : Par S a a')
    (sp : a.IsSpine) : ∀ recs es,
      Par S (hypotheses f p ms hs b a recs es) (hypotheses f p' ms' hs' b' a' recs es)
  | [], _ => .nil
  | (pos, _, _, _, _, ix) :: rest, es => by
    have sub := ha.fieldSub sp (es.take pos) hb
    exact .cons (.lams sub (.elim (hp.rename _) (hms.rename _) (hhs.rename _)
      ((Par.rfl' ix).subst (sub.upN _)) (.apps (.rfl' _) (vars_spine _ _) _ ((ha.getD sp _).rename _)))
      _ _) (Par.hypotheses f hp hms hhs hb ha sp rest es)

/-- **the reduct of an eliminator respects reduction of its parts.** -/
theorem Par.elimReduct (f : Nat) (F : Family) (C : Ctor) {p p' ms ms' hs hs' a a' m m' : Tm}
    (ps : p.IsSpine) (sp : a.IsSpine) (hp : Par S p p') (hms : Par S ms ms') (hhs : Par S hs hs')
    (ha : Par S a a') (hm : Par S m m') :
    Par S (elimReduct f F C p ms hs a m) (elimReduct f F C p' ms' hs' a' m') :=
  .apps (.hypotheses f hp hms hhs (hp.spineSub ps (.rfl' _)) ha sp _ _) (hypotheses_spine _ _ _ _ _ _ _ _)
    _ (.apps ha sp _ hm)

/-! ## complete developments -/

/-- a term to which every reduct in one parallel step reduces. -/
def Develops (S : Signature) (t d : Tm) : Prop := ∀ u, Par S t u → Par S u d

/-- the developments of the branches form a table. -/
theorem Tm.IsBranches.develop {bs : Tm} (table : bs.IsBranches)
    (each : ∀ v b, bs.find v = some b → ∃ d, Develops S b d) :
    ∃ ds : Tm, ds.IsBranches ∧ (∀ v, (bs.find v).isSome = (ds.find v).isSome) ∧
      ∀ v b d, bs.find v = some b → ds.find v = some d → Develops S b d := by
  induction bs with
  | nil => exact ⟨.nil, trivial, fun _ => rfl, fun _ _ _ e => by cases e⟩
  | branch v b rest _ ih =>
    have miss : ∀ {w c}, rest.find w = some c → v ≠ w := by
      rintro w c f rfl; rw [table.1] at f; cases f
    obtain ⟨ds, shape, same, dev⟩ := ih table.2 fun w c e =>
      each w c (by simp only [Tm.find, miss e, ite_false]; exact e)
    obtain ⟨d, hd⟩ := each v b (by simp [Tm.find])
    refine ⟨.branch v d ds, ⟨?_, shape⟩, fun w => ?_, fun w c e hc he => ?_⟩
    · have h := same v
      rw [table.1] at h
      exact Option.isNone_iff_eq_none.1 (by simpa using h.symm)
    · simp only [Tm.find]
      split
      · rfl
      · exact same w
    · simp only [Tm.find] at hc he
      split at hc
      · next h => rw [ite_eq_left h] at he; cases hc; cases he; exact hd
      · next h => rw [ite_eq_right h] at he; exact dev w c e hc he
  | _ => exact table.elim

/-- the development of an abstraction develops its body. -/
theorem Develops.body {k : Bool} {t b d : Tm} (h : Develops S (.lam k t b) d) :
    ∃ e, Develops S b e := by
  cases h _ (.rfl' _) with
  | @lam _ _ t' _ b' _ _ =>
    refine ⟨b', fun u step => ?_⟩
    cases h _ (.lam (.rfl' t) step) with
    | lam _ hb => exact hb

/-- the development of a constructor develops its fields. -/
theorem Develops.fields {f j c : Nat} {p a d : Tm} (h : Develops S (.con f j c p a) d) :
    ∃ e, Develops S a e := by
  cases h _ (.rfl' _) with
  | @con _ _ _ _ _ _ a' _ _ =>
    refine ⟨a', fun u step => ?_⟩
    cases h _ (.con (.rfl' p) step) with
    | con _ ha => exact ha

/-- the development of an application. -/
theorem Develops.app {k : Bool} {f a df da : Tm} (hf : Develops S f df) (ha : Develops S a da) :
    ∃ d, Develops S (.app k f a) d := by
  by_cases redex : ∃ t b, f = .lam k t b
  · obtain ⟨t, b, rfl⟩ := redex
    obtain ⟨db, hb⟩ := hf.body
    refine ⟨db.inst da, fun u step => ?_⟩
    cases step with
    | app hf' ha' =>
      cases hf' with
      | lam _ hb' => exact .beta (hb _ hb') (ha _ ha')
    | beta hb' ha' => exact (hb _ hb').inst (ha _ ha')
  · refine ⟨.app k df da, fun u step => ?_⟩
    cases step with
    | app hf' ha' => exact .app (hf _ hf') (ha _ ha')
    | beta => exact absurd ⟨_, _, rfl⟩ redex

/-- the development of a literal case. -/
theorem Develops.litCase {p bs d s dp dbs dd ds : Tm} (hp : Develops S p dp)
    (hbs : Develops S bs dbs) (each : ∀ v b, bs.find v = some b → ∃ d, Develops S b d)
    (hd : Develops S d dd) (hs : Develops S s ds) : ∃ e, Develops S (.litCase p bs d s) e := by
  by_cases table : bs.IsBranches
  · obtain ⟨es, shape, same, dev⟩ := table.develop each
    have reduct : ∀ {p' bs' d' s'}, Par S p p' → bs'.IsBranches →
        (∀ v, (bs.find v).isSome = (bs'.find v).isSome) →
        (∀ v b b', bs.find v = some b → bs'.find v = some b' → Par S b b') →
        Par S d d' → Par S s s' → Par S (.litCase p' bs' d' s') (.litCase dp es dd ds) := by
      intro p' bs' d' s' hp' right eq steps hd' hs'
      refine .table (hp _ hp') right shape (fun v => (eq v).symm.trans (same v)) ?_ (hd _ hd') (hs _ hs')
      intro v b' e hb' he
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((eq v).trans (by rw [hb']; rfl))
      exact dev v b e hb he _ (steps v b b' hb hb')
    have cong : ∀ {p' bs' d' s'}, Par S p p' → Par S bs bs' → Par S d d' → Par S s s' →
        Par S (.litCase p' bs' d' s') (.litCase dp es dd ds) := fun hp' hbs' hd' hs' =>
      have h := hbs'.find table
      reduct hp' h.1 (fun v => (h.2 v).1) (fun v => (h.2 v).2) hd' hs'
    by_cases value : ∃ v, s = .lit v
    · obtain ⟨v, rfl⟩ := value
      have fixed : ∀ {s'}, Par S (.lit v) s' → s' = .lit v := fun h => by cases h; rfl
      cases found : bs.find v with
      | none =>
        have away : es.find v = none := by
          have h := same v; rw [found] at h
          exact Option.isNone_iff_eq_none.1 (by simpa using h.symm)
        refine ⟨dd, fun u step => ?_⟩
        cases step with
        | litCase _ hbs' hd' hs' =>
          cases fixed hs'
          have h := hbs'.find table
          refine .litFallback h.1 ?_ (hd _ hd')
          have k := (h.2 v).1; rw [found] at k
          exact Option.isNone_iff_eq_none.1 (by simpa using k.symm)
        | table _ _ right eq _ hd' hs' =>
          cases fixed hs'
          refine .litFallback right ?_ (hd _ hd')
          have k := eq v; rw [found] at k
          exact Option.isNone_iff_eq_none.1 (by simpa using k.symm)
        | litBranch _ hit => rw [found] at hit; cases hit
        | litFallback _ _ hd' => exact hd _ hd'
      | some b =>
        obtain ⟨e, he⟩ := each v b found
        refine ⟨e, fun u step => ?_⟩
        cases step with
        | litCase _ hbs' _ hs' =>
          cases fixed hs'
          have h := hbs'.find table
          have k := (h.2 v).1; rw [found] at k
          obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 k.symm
          exact .litBranch h.1 hb' (he _ ((h.2 v).2 b b' found hb'))
        | table _ _ right eq steps _ hs' =>
          cases fixed hs'
          have k := eq v; rw [found] at k
          obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 k.symm
          exact .litBranch right hb' (he _ (steps v b b' found hb'))
        | litBranch _ hit hb' => rw [found] at hit; cases hit; exact he _ hb'
        | litFallback _ miss => rw [found] at miss; cases miss
    · refine ⟨.litCase dp es dd ds, fun u step => ?_⟩
      cases step with
      | litCase hp' hbs' hd' hs' => exact cong hp' hbs' hd' hs'
      | table hp' _ right eq steps hd' hs' => exact reduct hp' right eq steps hd' hs'
      | litBranch => exact absurd ⟨_, rfl⟩ value
      | litFallback => exact absurd ⟨_, rfl⟩ value
  · refine ⟨.litCase dp dbs dd ds, fun u step => ?_⟩
    cases step with
    | litCase hp' hbs' hd' hs' => exact .litCase (hp _ hp') (hbs _ hbs') (hd _ hd') (hs _ hs')
    | table _ left => exact absurd left table
    | litBranch left => exact absurd left table
    | litFallback left => exact absurd left table

/-- the development of an eliminator. -/
theorem Develops.elim {f j : Nat} {p ms hs ix s dp dms dhs dix ds : Tm} (hp : Develops S p dp)
    (hms : Develops S ms dms) (hhs : Develops S hs dhs) (hix : Develops S ix dix)
    (h : Develops S s ds) : ∃ e, Develops S (.elim f j p ms hs ix s) e := by
  by_cases redex : ∃ F M c C q a m, S.families f = some F ∧ F.members[j]? = some M ∧
      M.ctors[c]? = some C ∧ p.IsSpine ∧ a.IsSpine ∧ hs.get (F.methodIndex j c) = some m ∧
      s = .con f j c q a
  · obtain ⟨F, M, c, C, q, a, m, family, member, ctor, ps, as_, get, rfl⟩ := redex
    obtain ⟨da, ha⟩ := h.fields
    obtain ⟨dm, get', _⟩ := (hhs _ (.rfl' _)).get get
    refine ⟨elimReduct f F C dp dms dhs da dm, fun u step => ?_⟩
    cases step with
    | elim hp' hms' hhs' _ hs' =>
      cases hs' with
      | con _ ha' =>
        obtain ⟨_, here, _⟩ := hhs'.get get
        exact .iota family member ctor (hp'.isSpine ps) (ha'.isSpine as_) here (hp _ hp')
          (hms _ hms') (hhs _ hhs') (ha _ ha') get'
    | iota family' member' ctor' _ _ _ hp' hms' hhs' ha' found =>
      rw [family] at family'; cases family'
      rw [member] at member'; cases member'
      rw [ctor] at ctor'; cases ctor'
      obtain ⟨m', e, hm⟩ := (hhs _ hhs').get found
      rw [get'] at e; cases e
      exact .elimReduct f F C (hp'.isSpine ps) (ha'.isSpine as_) (hp _ hp') (hms _ hms')
        (hhs _ hhs') (ha _ ha') hm
  · refine ⟨.elim f j dp dms dhs dix ds, fun u step => ?_⟩
    cases step with
    | elim hp' hms' hhs' hix' hs' =>
      exact .elim (hp _ hp') (hms _ hms') (hhs _ hhs') (hix _ hix') (h _ hs')
    | iota family member ctor ps as_ get =>
      exact absurd ⟨_, _, _, _, _, _, _, family, member, ctor, ps, as_, get, rfl⟩ redex

/-- **every term has a complete development.** -/
theorem Tm.develops (t : Tm) : (∃ d, Develops S t d) ∧
    ∀ v b, t.find v = some b → ∃ d, Develops S b d := by
  induction t
  case app ihf iha => exact ⟨ihf.1.choose_spec.app iha.1.choose_spec, fun _ _ e => by cases e⟩
  case litCase ihp ihb ihd ihs =>
    exact ⟨ihp.1.choose_spec.litCase ihb.1.choose_spec ihb.2 ihd.1.choose_spec ihs.1.choose_spec,
      fun _ _ e => by cases e⟩
  case elim ihp ihms ihhs ihix ih =>
    exact ⟨ihp.1.choose_spec.elim ihms.1.choose_spec ihhs.1.choose_spec ihix.1.choose_spec
      ih.1.choose_spec, fun _ _ e => by cases e⟩
  case split f j _ _ _ _ _ ihp ihms ihhs ihix ih =>
    refine ⟨⟨.elim f j ihp.1.choose ihms.1.choose ihhs.1.choose ihix.1.choose ih.1.choose,
      fun u step => ?_⟩, fun _ _ e => by cases e⟩
    cases step with
    | split a b c d e =>
      exact .splitElim (ihp.1.choose_spec _ a) (ihms.1.choose_spec _ b) (ihhs.1.choose_spec _ c)
        (ihix.1.choose_spec _ d) (ih.1.choose_spec _ e)
    | splitElim a b c d e =>
      exact .elim (ihp.1.choose_spec _ a) (ihms.1.choose_spec _ b) (ihhs.1.choose_spec _ c)
        (ihix.1.choose_spec _ d) (ih.1.choose_spec _ e)
  case call g ks a ih =>
    obtain ⟨⟨da, ha⟩, _⟩ := ih
    refine ⟨?_, fun _ _ e => by cases e⟩
    by_cases fits : a.Fits ks
    · refine ⟨apps (.const g) ks da, fun u step => ?_⟩
      cases step with
      | call h => exact .callApps (h.fits fits) (ha _ h)
      | callApps _ h => exact (ha _ h).apps (h.fits fits).isSpine ks (.const g)
    · refine ⟨.call g ks da, fun u step => ?_⟩
      cases step with
      | call h => exact .call (ha _ h)
      | callApps full => exact absurd full fits
  case branch w b rest ihb ihr =>
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    obtain ⟨⟨dr, hr⟩, each⟩ := ihr
    refine ⟨⟨.branch w db dr, fun u step => ?_⟩, fun v c e => ?_⟩
    · cases step with
      | branch one more => exact .branch (hb _ one) (hr _ more)
    · simp only [Tm.find] at e
      split at e
      · cases e; exact ⟨db, hb⟩
      · exact each v c e
  case letE iht iha ihb =>
    obtain ⟨⟨dt, ht⟩, _⟩ := iht
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    refine ⟨⟨db.inst da, fun u step => ?_⟩, fun _ _ e => by cases e⟩
    cases step with
    | letE _ ha' hb' => exact .zeta (ha _ ha') (hb _ hb')
    | zeta ha' hb' => exact (hb _ hb').inst (ha _ ha')
  case jElim a x p d y q iha ihx ihp ihd ihy ihq =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨dx, hx⟩, _⟩ := ihx
    obtain ⟨⟨dp, hp⟩, _⟩ := ihp
    obtain ⟨⟨dd, hd⟩, _⟩ := ihd
    obtain ⟨⟨dy, hy⟩, _⟩ := ihy
    obtain ⟨⟨dq, hq⟩, _⟩ := ihq
    refine ⟨?_, fun _ _ e => by cases e⟩
    by_cases redex : ∃ b z, q = .refl b z
    · obtain ⟨b, z, rfl⟩ := redex
      refine ⟨dd, fun u step => ?_⟩
      cases step with
      | jElim _ _ _ hd' _ hq' => cases hq'; exact .jRefl (hd _ hd')
      | jRefl hd' => exact hd _ hd'
    · refine ⟨.jElim da dx dp dd dy dq, fun u step => ?_⟩
      cases step with
      | jElim ha' hx' hp' hd' hy' hq' =>
        exact .jElim (ha _ ha') (hx _ hx') (hp _ hp') (hd _ hd') (hy _ hy') (hq _ hq')
      | jRefl => exact absurd ⟨_, _, rfl⟩ redex
  case prim o a ih =>
    obtain ⟨⟨da, ha⟩, _⟩ := ih
    refine ⟨?_, fun _ _ e => by cases e⟩
    by_cases redex : ∃ pr out, S.primitives o = some pr ∧ pr.lookup a = some out ∧ out.Scoped 0
    · obtain ⟨pr, out, found, entry, closed⟩ := redex
      refine ⟨out, fun u step => ?_⟩
      cases step with
      | prim ha' => exact .compute found (ha'.lookup entry) closed
      | compute found' entry' _ =>
        rw [found] at found'; cases found'
        rw [entry] at entry'; cases entry'
        exact .rfl' _
    · refine ⟨.prim o da, fun u step => ?_⟩
      cases step with
      | prim ha' => exact .prim (ha _ ha')
      | compute found entry closed => exact absurd ⟨_, _, found, entry, closed⟩ redex
  case const g =>
    refine ⟨?_, fun _ _ e => by cases e⟩
    by_cases redex : ∃ A body, S.definitions g = some (A, body) ∧ body.Scoped 0
    · obtain ⟨A, body, found, closed⟩ := redex
      refine ⟨body, fun u step => ?_⟩
      cases step with
      | const => exact .unfold found closed
      | unfold found' _ => rw [found] at found'; cases found'; exact .rfl' _
    · refine ⟨.const g, fun u step => ?_⟩
      cases step with
      | const => exact .const g
      | unfold found closed => exact absurd ⟨_, _, found, closed⟩ redex
  case var | sort | void | litTy | lit | byRun | nil =>
    all_goals exact ⟨⟨_, fun u step => by cases step; exact .rfl' _⟩, fun _ _ e => by cases e⟩
  case id iha ihx ihy =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨dx, hx⟩, _⟩ := ihx
    obtain ⟨⟨dy, hy⟩, _⟩ := ihy
    refine ⟨⟨.id da dx dy, fun u step => ?_⟩, fun _ _ e => by cases e⟩
    cases step with
    | id ha' hx' hy' => exact .id (ha _ ha') (hx _ hx') (hy _ hy')
  case pi iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.pi _ da db, fun u step => by cases step with
      | pi x y => exact .pi (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩
  case lam iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.lam _ da db, fun u step => by cases step with
      | lam x y => exact .lam (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩
  case abort iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.abort da db, fun u step => by cases step with
      | abort x y => exact .abort (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩
  case refl iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.refl da db, fun u step => by cases step with
      | refl x y => exact .refl (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩
  case data iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.data _ _ da db, fun u step => by cases step with
      | data x y => exact .data (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩
  case con iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.con _ _ _ da db, fun u step => by cases step with
      | con x y => exact .con (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩
  case cons iha ihb =>
    obtain ⟨⟨da, ha⟩, _⟩ := iha
    obtain ⟨⟨db, hb⟩, _⟩ := ihb
    exact ⟨⟨.cons da db, fun u step => by cases step with
      | cons x y => exact .cons (ha _ x) (hb _ y)⟩, fun _ _ e => by cases e⟩

/-! ## reduction in many steps -/

/-- the reflexive and transitive closure of parallel reduction. -/
inductive Pars (S : Signature) : Tm → Tm → Prop where
  | refl (t) : Pars S t t
  | step {t u v} : Par S t u → Pars S u v → Pars S t v

/-- one step is a reduction. -/
theorem Par.many {t u : Tm} (h : Par S t u) : Pars S t u := .step h (.refl _)

/-- reductions compose. -/
theorem Pars.trans {t u v : Tm} (first : Pars S t u) : Pars S u v → Pars S t v := by
  induction first with
  | refl => exact id
  | step h _ ih => exact fun rest => .step h (ih rest)

/-- one step against many. -/
theorem Pars.strip {t u v : Tm} (one : Par S t u) (many : Pars S t v) :
    ∃ w, Pars S u w ∧ Par S v w := by
  induction many generalizing u with
  | refl => exact ⟨u, .refl _, one⟩
  | @step t _ _ h _ ih =>
    obtain ⟨d, dev⟩ := (t.develops (S := S)).1
    obtain ⟨w, a, b⟩ := ih (dev _ h)
    exact ⟨w, .step (dev _ one) a, b⟩

/-- **raw reduction is confluent.** -/
theorem Pars.confluent {t u v : Tm} (first : Pars S t u) (second : Pars S t v) :
    ∃ w, Pars S u w ∧ Pars S v w := by
  induction first generalizing v with
  | refl => exact ⟨v, second, .refl _⟩
  | step h _ ih =>
    obtain ⟨w, a, b⟩ := Pars.strip h second
    obtain ⟨x, c, d⟩ := ih a
    exact ⟨x, c, .step b d⟩

/-- reduction is stable under substitution. -/
theorem Pars.subst {t u : Tm} (h : Pars S t u) (σ : Sub) : Pars S (t.subst σ) (u.subst σ) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (s.subst (.rfl' _)) ih

/-- a congruence in one argument lifts to many steps. -/
theorem Pars.map {f : Tm → Tm} (congruent : ∀ {t u}, Par S t u → Par S (f t) (f u))
    {t u : Tm} (h : Pars S t u) : Pars S (f t) (f u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (congruent s) ih

/-- raw conversion: having a common reduct. -/
def Conv (S : Signature) (t u : Tm) : Prop := ∃ v, Pars S t v ∧ Pars S u v

/-- conversion is reflexive. -/
theorem Conv.refl (t : Tm) : Conv S t t := ⟨t, .refl _, .refl _⟩

/-- conversion is symmetric. -/
theorem Conv.symm {t u : Tm} : Conv S t u → Conv S u t := fun ⟨v, a, b⟩ => ⟨v, b, a⟩

/-- **conversion is transitive.** -/
theorem Conv.trans {t u v : Tm} : Conv S t u → Conv S u v → Conv S t v := by
  intro ⟨a, ta, ua⟩ ⟨b, ub, vb⟩
  obtain ⟨c, ac, bc⟩ := Pars.confluent ua ub
  exact ⟨c, ta.trans ac, vb.trans bc⟩

/-- one step is a conversion. -/
theorem Par.conv {t u : Tm} (h : Par S t u) : Conv S t u := ⟨u, h.many, .refl _⟩

/-- conversion is stable under substitution. -/
theorem Conv.subst {t u : Tm} : Conv S t u → ∀ σ : Sub, Conv S (t.subst σ) (u.subst σ) :=
  fun ⟨v, a, b⟩ σ => ⟨v.subst σ, a.subst σ, b.subst σ⟩

/-- a congruence in one argument lifts to conversion. -/
theorem Conv.map {f : Tm → Tm} (congruent : ∀ {t u}, Par S t u → Par S (f t) (f u))
    {t u : Tm} : Conv S t u → Conv S (f t) (f u) :=
  fun ⟨v, a, b⟩ => ⟨f v, a.map congruent, b.map congruent⟩

end LambdaP.Full
