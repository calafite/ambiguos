/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Trees

/-!
# parallel reduction on raw terms

the computation rules of the calculus without types, applied anywhere in a term. parallel
reduction contracts any set of the redexes which are present. it is stable under renaming and
substitution, and it has the diamond property because every term has a complete development. two
tables of a literal case are compared by lookup, as in the congruence rule of the calculus, so the
order of the branches does not matter.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S : Signature}

/-- parallel reduction: contracts any set of the redexes present. -/
inductive Par (S : Signature) : Tm → Tm → Prop where
  | var (n) : Par S (.var n) (.var n)
  | sort (i) : Par S (.sort i) (.sort i)
  | pi {k a a' b b'} : Par S a a' → Par S b b' → Par S (.pi k a b) (.pi k a' b')
  | lam {k a a' b b'} : Par S a a' → Par S b b' → Par S (.lam k a b) (.lam k a' b')
  | app {k f f' a a'} : Par S f f' → Par S a a' → Par S (.app k f a) (.app k f' a')
  | letE {k t t' a a' b b'} : Par S t t' → Par S a a' → Par S b b' →
      Par S (.letE k t a b) (.letE k t' a' b')
  | void : Par S .void .void
  | abort {a a' e e'} : Par S a a' → Par S e e' → Par S (.abort a e) (.abort a' e')
  | id {a a' x x' y y'} : Par S a a' → Par S x x' → Par S y y' →
      Par S (.id a x y) (.id a' x' y')
  | refl {a a' x x'} : Par S a a' → Par S x x' → Par S (.refl a x) (.refl a' x')
  | jElim {a a' x x' p p' d d' y y' q q'} : Par S a a' → Par S x x' → Par S p p' →
      Par S d d' → Par S y y' → Par S q q' →
      Par S (.jElim a x p d y q) (.jElim a' x' p' d' y' q')
  | litTy : Par S .litTy .litTy
  | lit (v) : Par S (.lit v) (.lit v)
  | litCase {p p' bs bs' d d' s s'} : Par S p p' → Par S bs bs' → Par S d d' → Par S s s' →
      Par S (.litCase p bs d s) (.litCase p' bs' d' s')
  | prim {o a a'} : Par S a a' → Par S (.prim o a) (.prim o a')
  | const (g) : Par S (.const g) (.const g)
  | byRun (i) : Par S (.byRun i) (.byRun i)
  | data {f j p p' ix ix'} : Par S p p' → Par S ix ix' →
      Par S (.data f j p ix) (.data f j p' ix')
  | con {f j c p p' a a'} : Par S p p' → Par S a a' →
      Par S (.con f j c p a) (.con f j c p' a')
  | elim {f j p p' ms ms' hs hs' ix ix' s s'} : Par S p p' → Par S ms ms' → Par S hs hs' →
      Par S ix ix' → Par S s s' → Par S (.elim f j p ms hs ix s) (.elim f j p' ms' hs' ix' s')
  | split {f j p p' ms ms' hs hs' ix ix' s s'} : Par S p p' → Par S ms ms' → Par S hs hs' →
      Par S ix ix' → Par S s s' →
      Par S (.split f j p ms hs ix s) (.split f j p' ms' hs' ix' s')
  /-- a source case is the recursor. -/
  | splitElim {f j p p' ms ms' hs hs' ix ix' s s'} : Par S p p' → Par S ms ms' → Par S hs hs' →
      Par S ix ix' → Par S s s' →
      Par S (.split f j p ms hs ix s) (.elim f j p' ms' hs' ix' s')
  | call {g ks a a'} : Par S a a' → Par S (.call g ks a) (.call g ks a')
  /-- a call of a higher-order primitive is the application of its definition. -/
  | callApps {g ks a a'} : a.Fits ks → Par S a a' → Par S (.call g ks a) (apps (.const g) ks a')
  | nil : Par S .nil .nil
  | cons {h h' t t'} : Par S h h' → Par S t t' → Par S (.cons h t) (.cons h' t')
  | branch {v b b' rest rest'} : Par S b b' → Par S rest rest' →
      Par S (.branch v b rest) (.branch v b' rest')
  /-- the tables of a literal case agree at every literal. -/
  | table {p p' bs bs' d d' s s'} : Par S p p' → bs.IsBranches → bs'.IsBranches →
      (∀ v, (bs.find v).isSome = (bs'.find v).isSome) →
      (∀ v b b', bs.find v = some b → bs'.find v = some b' → Par S b b') →
      Par S d d' → Par S s s' → Par S (.litCase p bs d s) (.litCase p' bs' d' s')
  | beta {k t b b' a a'} : Par S b b' → Par S a a' →
      Par S (.app k (.lam k t b) a) (b'.inst a')
  | zeta {k t a a' b b'} : Par S a a' → Par S b b' → Par S (.letE k t a b) (b'.inst a')
  | jRefl {a x p d d' y a' x'} : Par S d d' → Par S (.jElim a x p d y (.refl a' x')) d'
  | litBranch {p bs d v b b'} : bs.IsBranches → bs.find v = some b → Par S b b' →
      Par S (.litCase p bs d (.lit v)) b'
  | litFallback {p bs d d' v} : bs.IsBranches → bs.find v = none → Par S d d' →
      Par S (.litCase p bs d (.lit v)) d'
  | compute {o a pr out} : S.primitives o = some pr → pr.lookup a = some out → out.Scoped 0 →
      Par S (.prim o a) out
  | unfold {g A body} : S.definitions g = some (A, body) → body.Scoped 0 →
      Par S (.const g) body
  | iota {f F j M c C p p' ms ms' hs hs' ix q a a' m m'} : S.families f = some F →
      F.members[j]? = some M → M.ctors[c]? = some C → p.IsSpine → a.IsSpine →
      hs.get (F.methodIndex j c) = some m → Par S p p' → Par S ms ms' → Par S hs hs' → Par S a a' →
      hs'.get (F.methodIndex j c) = some m' →
      Par S (.elim f j p ms hs ix (.con f j c q a)) (elimReduct f F C p' ms' hs' a' m')

/-- parallel reduction is reflexive. -/
theorem Par.rfl' (t : Tm) : Par S t t := by
  induction t
  case litCase ihp ihb ihd ihs => exact .litCase ihp ihb ihd ihs
  all_goals constructor! <;> assumption

/-- a spine reduces to a spine. -/
theorem Par.isSpine {t u : Tm} (h : Par S t u) (sp : t.IsSpine) : u.IsSpine := by
  induction h <;> first | exact sp.elim | trivial | skip
  case cons ih => exact ih sp

/-- a full argument tuple reduces to a full argument tuple. -/
theorem Par.fits {t u : Tm} (h : Par S t u) {ks : List Bool} (fit : t.Fits ks) : u.Fits ks := by
  induction h generalizing ks <;> cases ks <;> first | exact fit.elim | trivial | skip
  case cons.cons ih k ks => exact ih (ks := ks) fit

/-- a member of a spine reduces to the member of its reduct. -/
theorem Par.get {t u : Tm} (h : Par S t u) : ∀ {n m}, t.get n = some m →
    ∃ m', u.get n = some m' ∧ Par S m m' := by
  induction h <;> intro n m found <;> try (simp only [Tm.get, reduceCtorEq] at found)
  case cons head tail _ ih =>
    cases n with
    | zero => cases found; exact ⟨_, rfl, head⟩
    | succ n => exact ih found

/-- a branch of a table reduces to the branch of its reduct at the same literal. -/
theorem Par.find {t u : Tm} (h : Par S t u) (table : t.IsBranches) :
    u.IsBranches ∧ ∀ v, (t.find v).isSome = (u.find v).isSome ∧
      ∀ b b', t.find v = some b → u.find v = some b' → Par S b b' := by
  induction h <;> first | exact table.elim | skip
  case nil => exact ⟨trivial, fun _ => ⟨rfl, fun _ _ e => by cases e⟩⟩
  case branch w b b' rest rest' one _ _ ih =>
    obtain ⟨other, same⟩ := ih table.2
    refine ⟨⟨?_, other⟩, fun v => ?_⟩
    · have h := (same w).1
      rw [table.1] at h
      exact Option.isNone_iff_eq_none.1 (by simpa using h.symm)
    · simp only [Tm.find]
      split
      · exact ⟨rfl, fun _ _ e e' => by cases e; cases e'; exact one⟩
      · exact same v

/-- the tree of a canonical term is not changed by reduction. -/
theorem Par.skeleton {t u : Tm} (h : Par S t u) : ∀ {k}, t.skeleton = some k →
    u.skeleton = some k := by
  induction h <;> intro k found <;> try (simp only [Tm.skeleton, reduceCtorEq] at found)
  case lit => exact found
  case con _ _ _ ih =>
    simp only [Option.map_eq_some_iff] at found
    obtain ⟨l, e, rfl⟩ := found
    simp only [Tm.skeleton, ih e, Option.map_some]
  case nil => exact found
  case cons _ _ ihh iht =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
    obtain ⟨x, ex, y, ey, e⟩ := found
    simp only [Tm.skeleton, ihh ex, iht ey, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact e

/-- substitution keeps the tree of a canonical term. -/
theorem Tm.skeleton_subst (t : Tm) (σ : Sub) : ∀ {k}, t.skeleton = some k →
    (t.subst σ).skeleton = some k := by
  induction t <;> intro k found <;> try (simp only [Tm.skeleton, reduceCtorEq] at found)
  case lit => exact found
  case con _ ih =>
    simp only [Option.map_eq_some_iff] at found
    obtain ⟨l, e, rfl⟩ := found
    simp only [Tm.subst, Tm.skeleton, ih e, Option.map_some]
  case nil => exact found
  case cons ihh iht =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
    obtain ⟨x, ex, y, ey, e⟩ := found
    simp only [Tm.subst, Tm.skeleton, ihh ex, iht ey, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    exact e

/-- substitution keeps the entry which a canonical tuple selects. -/
theorem Primitive.lookup_subst {t out : Tm} {pr : Primitive} (σ : Sub)
    (found : pr.lookup t = some out) : pr.lookup (t.subst σ) = some out := by
  unfold Primitive.lookup at *
  obtain ⟨k, e, hk⟩ := Option.bind_eq_some_iff.1 found
  rw [t.skeleton_subst σ e]
  exact hk

/-- a table reads the same entry after reduction of its arguments. -/
theorem Par.lookup {t u out : Tm} (h : Par S t u) {pr : Primitive}
    (found : pr.lookup t = some out) : pr.lookup u = some out := by
  unfold Primitive.lookup at *
  obtain ⟨k, e, hk⟩ := Option.bind_eq_some_iff.1 found
  rw [h.skeleton e]
  exact hk

/-! ## substitution -/

/-- reduction of substitutions, variable by variable. -/
def ParSub (S : Signature) (σ τ : Sub) : Prop := ∀ n, Par S (σ n) (τ n)

/-- a substitution reduces to itself. -/
theorem ParSub.rfl' (σ : Sub) : ParSub S σ σ := fun _ => .rfl' _

/-- one more term extends a reduction of substitutions. -/
theorem ParSub.cons {a b : Tm} {σ τ : Sub} (h : Par S a b) (rest : ParSub S σ τ) :
    ParSub S (Sub.cons a σ) (Sub.cons b τ) := by
  intro n
  cases n with
  | zero => exact h
  | succ n => exact rest n

/-- the selection of the branch after renaming. -/
theorem find_rename_some {bs b : Tm} {v : Nat} (table : bs.IsBranches) (r : Ren)
    (found : bs.find v = some b) : (bs.rename r).find v = some (b.rename r) := by
  rw [find_rename r bs table, found]; rfl

/-- the selection of the branch after substitution. -/
theorem find_subst_some {bs b : Tm} {v : Nat} (table : bs.IsBranches) (σ : Sub)
    (found : bs.find v = some b) : (bs.subst σ).find v = some (b.subst σ) := by
  rw [find_subst σ bs table, found]; rfl

/-- reduction is stable under renaming. -/
theorem Par.rename {t u : Tm} (step : Par S t u) : ∀ r : Ren, Par S (t.rename r) (u.rename r) := by
  induction step <;> intro r
  case table left right same _ _ _ ihp ihb ihd ihs =>
    refine .table (ihp r) (left.rename r) (right.rename r) (fun v => ?_) (fun v b b' e e' => ?_)
      (ihd r) (ihs r)
    · rw [find_rename r _ left, find_rename r _ right, Option.isSome_map, Option.isSome_map, same]
    · rw [find_rename r _ left, Option.map_eq_some_iff] at e
      rw [find_rename r _ right, Option.map_eq_some_iff] at e'
      obtain ⟨x, ex, rfl⟩ := e
      obtain ⟨y, ey, rfl⟩ := e'
      exact ihb v x y ex ey r
  case beta ihb iha => rw [Tm.rename_inst]; exact .beta (ihb _) (iha _)
  case zeta iha ihb => rw [Tm.rename_inst]; exact .zeta (iha _) (ihb _)
  case jRefl ih => exact .jRefl (ih r)
  case litBranch table found _ ih =>
    exact .litBranch (table.rename r) (find_rename_some table r found) (ih r)
  case litFallback table found _ ih =>
    exact .litFallback (table.rename r) (by rw [find_rename r _ table, found]; rfl) (ih r)
  case compute pr _ found entry closed =>
    rw [closed_rename closed]
    refine .compute found ?_ closed
    rw [rename_eq_subst]
    exact pr.lookup_subst _ entry
  case unfold found closed => rw [closed_rename closed]; exact .unfold found closed
  case iota family member ctor ps as_ here hp hms hhs ha get ihp ihms ihhs iha =>
    rw [elimReduct_rename r _ _ _ _ _ _ _ _ (hp.isSpine ps) (ha.isSpine as_)]
    exact .iota family member ctor (ps.rename r) (as_.rename r) (get_rename r _ _ _ here) (ihp r)
      (ihms r) (ihhs r) (iha r) (get_rename r _ _ _ get)
  case callApps fits _ ih => rw [apps_rename]; exact .callApps (fits.rename r) (ih r)
  case litCase ihp ihb ihd ihs => exact .litCase (ihp r) (ihb r) (ihd r) (ihs r)
  all_goals simp only [Tm.rename]; constructor! <;> (first | apply_assumption)

/-- reduction of substitutions under a binder. -/
theorem ParSub.up {σ τ : Sub} (h : ParSub S σ τ) : ParSub S σ.up τ.up := by
  intro n
  cases n with
  | zero => exact .var 0
  | succ n => exact (h n).rename Nat.succ

/-- reduction of substitutions under several binders. -/
theorem ParSub.upN {σ τ : Sub} (h : ParSub S σ τ) : ∀ n, ParSub S (Sub.upN n σ) (Sub.upN n τ)
  | 0 => h
  | n + 1 => (ParSub.upN h n).up

/-- reduction is stable under substitution. -/
theorem Par.subst {t u : Tm} (step : Par S t u) :
    ∀ {σ τ : Sub}, ParSub S σ τ → Par S (t.subst σ) (u.subst τ) := by
  induction step <;> intro σ τ h
  case var n => exact h n
  case table left right same _ _ _ ihp ihb ihd ihs =>
    refine .table (ihp h) (left.subst σ) (right.subst τ) (fun v => ?_) (fun v b b' e e' => ?_)
      (ihd h) (ihs h)
    · rw [find_subst σ _ left, find_subst τ _ right, Option.isSome_map, Option.isSome_map, same]
    · rw [find_subst σ _ left, Option.map_eq_some_iff] at e
      rw [find_subst τ _ right, Option.map_eq_some_iff] at e'
      obtain ⟨x, ex, rfl⟩ := e
      obtain ⟨y, ey, rfl⟩ := e'
      exact ihb v x y ex ey h
  case beta ihb iha => rw [Tm.subst_inst]; exact .beta (ihb h.up) (iha h)
  case zeta iha ihb => rw [Tm.subst_inst]; exact .zeta (iha h) (ihb h.up)
  case jRefl ih => exact .jRefl (ih h)
  case litBranch table found _ ih =>
    exact .litBranch (table.subst σ) (find_subst_some table σ found) (ih h)
  case litFallback table found _ ih =>
    exact .litFallback (table.subst σ) (by rw [find_subst σ _ table, found]; rfl) (ih h)
  case compute pr _ found entry closed =>
    rw [closed_subst closed]
    exact .compute found (pr.lookup_subst σ entry) closed
  case unfold found closed => rw [closed_subst closed]; exact .unfold found closed
  case iota family member ctor ps as_ here hp hms hhs ha get ihp ihms ihhs iha =>
    rw [elimReduct_subst τ _ _ _ _ _ _ _ _ (hp.isSpine ps) (ha.isSpine as_)]
    exact .iota family member ctor (ps.subst σ) (as_.subst σ) (get_subst σ _ _ _ here) (ihp h)
      (ihms h) (ihhs h) (iha h) (get_subst τ _ _ _ get)
  case callApps fits step ih =>
    rw [apps_subst τ _ (step.fits fits).isSpine]
    exact .callApps (fits.subst σ) (ih h)
  case litCase ihp ihb ihd ihs => exact .litCase (ihp h) (ihb h) (ihd h) (ihs h)
  all_goals
    simp only [Tm.subst]
    constructor! <;> first
      | (apply_assumption; exact h)
      | (apply_assumption; exact h.up)

/-- instantiation respects reduction on both sides. -/
theorem Par.inst {b b' a a' : Tm} (hb : Par S b b') (ha : Par S a a') :
    Par S (b.inst a) (b'.inst a') :=
  hb.subst (.cons ha (.rfl' _))

end LambdaP.Full
