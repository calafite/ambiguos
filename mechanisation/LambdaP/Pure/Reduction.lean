/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Pure.Syntax

/-!
# reduction, confluence and conversion

parallel reduction has the diamond property by takahashi's complete
development, so conversion (having a common reduct) is an equivalence, and
type formers and constructors are injective and distinct up to it.
-/

namespace LambdaP.Pure

/-- the recursion hypothesis which the eliminator of trees passes to its step:
a function from a child position to the eliminator at that child. -/
def recursive (motive step children : Tm) : Tm :=
  .lam true (.wElim motive.shift step.shift (.app true children.shift (.var 0)))

/-- parallel reduction: contracts any set of the redexes present. -/
inductive Par : Tm → Tm → Prop where
  | var (n) : Par (.var n) (.var n)
  | sort (i) : Par (.sort i) (.sort i)
  | bool : Par .bool .bool
  | tt : Par .tt .tt
  | ff : Par .ff .ff
  | nat : Par .nat .nat
  | zero : Par .zero .zero
  | void : Par .void .void
  | pi {k a a' b b'} : Par a a' → Par b b' → Par (.pi k a b) (.pi k a' b')
  | lam {k b b'} : Par b b' → Par (.lam k b) (.lam k b')
  | app {k f f' a a'} : Par f f' → Par a a' → Par (.app k f a) (.app k f' a')
  | letE {k a a' b b'} : Par a a' → Par b b' → Par (.letE k a b) (.letE k a' b')
  | boolElim {p p' t t' f f' b b'} : Par p p' → Par t t' → Par f f' → Par b b' →
      Par (.boolElim p t f b) (.boolElim p' t' f' b')
  | succ {n n'} : Par n n' → Par (.succ n) (.succ n')
  | natElim {p p' z z' s s' n n'} : Par p p' → Par z z' → Par s s' → Par n n' →
      Par (.natElim p z s n) (.natElim p' z' s' n')
  | abort {e e'} : Par e e' → Par (.abort e) (.abort e')
  | id {a a' x x' y y'} : Par a a' → Par x x' → Par y y' → Par (.id a x y) (.id a' x' y')
  | refl {x x'} : Par x x' → Par (.refl x) (.refl x')
  | jElim {p p' d d' q q'} : Par p p' → Par d d' → Par q q' →
      Par (.jElim p d q) (.jElim p' d' q')
  | wty {a a' b b'} : Par a a' → Par b b' → Par (.wty a b) (.wty a' b')
  | sup {a a' f f'} : Par a a' → Par f f' → Par (.sup a f) (.sup a' f')
  | wElim {p p' s s' w w'} : Par p p' → Par s s' → Par w w' →
      Par (.wElim p s w) (.wElim p' s' w')
  | beta {k b b' a a'} : Par b b' → Par a a' → Par (.app k (.lam k b) a) (b'.inst a')
  | zeta {k a a' b b'} : Par a a' → Par b b' → Par (.letE k a b) (b'.inst a')
  | boolTrue {p t t' f} : Par t t' → Par (.boolElim p t f .tt) t'
  | boolFalse {p t f f'} : Par f f' → Par (.boolElim p t f .ff) f'
  | natZero {p z z' s} : Par z z' → Par (.natElim p z s .zero) z'
  | natSucc {p p' z z' s s' n n'} : Par p p' → Par z z' → Par s s' → Par n n' →
      Par (.natElim p z s (.succ n)) (.app true (.app true s' n') (.natElim p' z' s' n'))
  | jRefl {p d d' x} : Par d d' → Par (.jElim p d (.refl x)) d'
  | wSup {p p' s s' a a' f f'} : Par p p' → Par s s' → Par a a' → Par f f' →
      Par (.wElim p s (.sup a f))
        (.app true (.app true (.app true s' a') f') (recursive p' s' f'))

/-- parallel reduction is reflexive. -/
theorem Par.rfl' (t : Tm) : Par t t := by
  induction t <;> constructor <;> assumption

/-- renaming commutes with instantiation. -/
theorem Tm.rename_inst (body a : Tm) (r : Ren) :
    (body.inst a).rename r = (body.rename r.up).inst (a.rename r) := by
  unfold Tm.inst
  rw [Tm.rename_subst, Tm.subst_rename]
  congr 1
  funext n; cases n <;> rfl

/-- a shifted term renamed under a binder. -/
theorem Tm.shift_rename (t : Tm) (r : Ren) : t.shift.rename r.up = (t.rename r).shift := by
  simp only [Tm.shift, Tm.rename_rename]
  rfl

/-- a shifted term substituted under a binder. -/
theorem Tm.shift_subst_up (t : Tm) (σ : Sub) : t.shift.subst σ.up = (t.subst σ).shift := by
  simp only [Tm.shift, Tm.subst_rename, Tm.rename_subst]
  rfl

/-- renaming the recursion hypothesis of trees. -/
theorem recursive_rename (p s f : Tm) (r : Ren) :
    (recursive p s f).rename r = recursive (p.rename r) (s.rename r) (f.rename r) := by
  simp only [recursive, Tm.rename, Tm.shift_rename]
  rfl

/-- substituting in the recursion hypothesis of trees. -/
theorem recursive_subst (p s f : Tm) (σ : Sub) :
    (recursive p s f).subst σ = recursive (p.subst σ) (s.subst σ) (f.subst σ) := by
  simp only [recursive, Tm.subst, Tm.shift_subst_up]
  rfl

/-- reduction is stable under renaming. -/
theorem Par.rename {t u} (step : Par t u) : ∀ r : Ren, Par (t.rename r) (u.rename r) := by
  induction step <;> intro r
  case beta ihb iha =>
      rw [Tm.rename_inst]; exact .beta (ihb _) (iha _)
  case zeta iha ihb =>
      rw [Tm.rename_inst]; exact .zeta (iha _) (ihb _)
  case wSup ihp ihs iha ihf =>
      simp only [Tm.rename, recursive_rename]
      exact .wSup (ihp _) (ihs _) (iha _) (ihf _)
  all_goals simp only [Tm.rename]; constructor <;> (first | apply_assumption)

/-- reduction of substitutions, variable by variable. -/
def ParSub (σ τ : Sub) : Prop := ∀ n, Par (σ n) (τ n)

/-- reduction of substitutions under a binder. -/
theorem ParSub.up {σ τ : Sub} (h : ParSub σ τ) : ParSub σ.up τ.up := by
  intro n
  cases n with
  | zero => exact .var 0
  | succ n => exact (h n).rename Nat.succ

/-- reduction is stable under substitution. -/
theorem Par.subst {t u} (step : Par t u) :
    ∀ {σ τ : Sub}, ParSub σ τ → Par (t.subst σ) (u.subst τ) := by
  induction step <;> intro σ τ h
  case var n => exact h n
  case beta ihb iha =>
      rw [Tm.subst_inst]; exact .beta (ihb h.up) (iha h)
  case zeta iha ihb =>
      rw [Tm.subst_inst]; exact .zeta (iha h) (ihb h.up)
  case wSup ihp ihs iha ihf =>
      simp only [Tm.subst, recursive_subst]
      exact .wSup (ihp h) (ihs h) (iha h) (ihf h)
  all_goals
    simp only [Tm.subst]
    constructor <;> first
      | (apply_assumption; exact h)
      | (apply_assumption; exact h.up)

/-- the complete development: contracts every redex present at once. -/
def Tm.dev : Tm → Tm
  | .var n => .var n
  | .sort i => .sort i
  | .pi k a b => .pi k a.dev b.dev
  | .lam k b => .lam k b.dev
  | .app k (.lam k' b) a =>
      if k = k' then b.dev.inst a.dev else .app k (.lam k' b.dev) a.dev
  | .app k f a => .app k f.dev a.dev
  | .letE _ a b => b.dev.inst a.dev
  | .bool => .bool
  | .tt => .tt
  | .ff => .ff
  | .boolElim _ t _ .tt => t.dev
  | .boolElim _ _ f .ff => f.dev
  | .boolElim p t f b => .boolElim p.dev t.dev f.dev b.dev
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ n.dev
  | .natElim _ z _ .zero => z.dev
  | .natElim p z s (.succ n) =>
      .app true (.app true s.dev n.dev) (.natElim p.dev z.dev s.dev n.dev)
  | .natElim p z s n => .natElim p.dev z.dev s.dev n.dev
  | .void => .void
  | .abort e => .abort e.dev
  | .id a x y => .id a.dev x.dev y.dev
  | .refl x => .refl x.dev
  | .jElim _ d (.refl _) => d.dev
  | .jElim p d q => .jElim p.dev d.dev q.dev
  | .wty a b => .wty a.dev b.dev
  | .sup a f => .sup a.dev f.dev
  | .wElim p s (.sup a f) =>
      .app true (.app true (.app true s.dev a.dev) f.dev) (recursive p.dev s.dev f.dev)
  | .wElim p s w => .wElim p.dev s.dev w.dev

/-- instantiation respects reduction on both sides. -/
theorem Par.inst {b b' a a'} (hb : Par b b') (ha : Par a a') : Par (b.inst a) (b'.inst a') :=
  hb.subst fun n => by
    cases n with
    | zero => exact ha
    | succ n => exact .var n

/-- the recursion hypothesis of trees respects reduction. -/
theorem Par.recursive {p p' s s' f f'} (hp : Par p p') (hs : Par s s') (hf : Par f f') :
    Par (recursive p s f) (recursive p' s' f') :=
  .lam (.wElim (hp.rename _) (hs.rename _) (.app (hf.rename _) (.var 0)))

/-- **the triangle property.** every reduct reduces on to the complete
development. -/
theorem Par.triangle {t u} (step : Par t u) : Par u t.dev := by
  induction step
  case app k f f' a a' hf ha ihf iha =>
      cases f
      case lam k' b =>
        cases hf with
        | lam hb =>
          cases ihf with
          | lam ihb =>
            simp only [Tm.dev]
            split
            · next same => subst same; exact .beta ihb iha
            · exact .app (.lam ihb) iha
      all_goals simp only [Tm.dev] at *; exact .app ihf iha
  case boolElim p p' t t' f f' b b' _ _ _ hb ihp iht ihf ihb =>
      cases b
      case tt => cases hb; exact .boolTrue iht
      case ff => cases hb; exact .boolFalse ihf
      all_goals simp only [Tm.dev] at *; exact .boolElim ihp iht ihf ihb
  case natElim p p' z z' s s' n n' _ _ _ hn ihp ihz ihs ihn =>
      cases n
      case zero => cases hn; exact .natZero ihz
      case succ m =>
        cases hn with
        | succ hm =>
          cases ihn with
          | succ ihm => exact .natSucc ihp ihz ihs ihm
      all_goals simp only [Tm.dev] at *; exact .natElim ihp ihz ihs ihn
  case jElim p p' d d' q q' _ _ hq ihp ihd ihq =>
      cases q
      case refl x => cases hq; exact .jRefl ihd
      all_goals simp only [Tm.dev] at *; exact .jElim ihp ihd ihq
  case wElim p p' s s' w w' _ _ hw ihp ihs ihw =>
      cases w
      case sup a f =>
        cases hw with
        | sup ha hf =>
          cases ihw with
          | sup iha ihf => exact .wSup ihp ihs iha ihf
      all_goals simp only [Tm.dev] at *; exact .wElim ihp ihs ihw
  case beta ihb iha =>
      simp only [Tm.dev, ite_true]; exact ihb.inst iha
  case zeta iha ihb => exact ihb.inst iha
  case boolTrue ih => simpa only [Tm.dev] using ih
  case boolFalse ih => simpa only [Tm.dev] using ih
  case natZero ih => simpa only [Tm.dev] using ih
  case natSucc ihp ihz ihs ihn =>
      exact .app (.app ihs ihn) (.natElim ihp ihz ihs ihn)
  case jRefl ih => simpa only [Tm.dev] using ih
  case wSup ihp ihs iha ihf =>
      exact .app (.app (.app ihs iha) ihf) (ihp.recursive ihs ihf)
  all_goals simp only [Tm.dev]; constructor <;> assumption

/-- reflexive and transitive closure of parallel reduction. -/
inductive Red : Tm → Tm → Prop where
  | refl (t) : Red t t
  | step {t u v} : Par t u → Red u v → Red t v

/-- one step is a reduction. -/
theorem Red.one {t u} (h : Par t u) : Red t u := .step h (.refl _)

/-- reductions compose. -/
theorem Red.trans {t u v} (first : Red t u) : Red u v → Red t v := by
  induction first with
  | refl => exact id
  | step h _ ih => exact fun rest => .step h (ih rest)

/-- the strip lemma. -/
theorem Red.strip {t u v} (one : Par t u) (many : Red t v) :
    ∃ w, Red u w ∧ Par v w := by
  induction many generalizing u with
  | refl => exact ⟨u, .refl _, one⟩
  | step h _ ih =>
      obtain ⟨w, a, b⟩ := ih h.triangle
      exact ⟨w, .step one.triangle a, b⟩

/-- **confluence.** -/
theorem Red.confluent {t u v} (first : Red t u) (second : Red t v) :
    ∃ w, Red u w ∧ Red v w := by
  induction first generalizing v with
  | refl => exact ⟨v, second, .refl _⟩
  | step h _ ih =>
      obtain ⟨w, a, b⟩ := Red.strip h second
      obtain ⟨x, c, d⟩ := ih a
      exact ⟨x, c, .step b d⟩

/-- conversion: having a common reduct. -/
def Conv (t u : Tm) : Prop := ∃ v, Red t v ∧ Red u v

/-- conversion is reflexive. -/
theorem Conv.refl (t : Tm) : Conv t t := ⟨t, .refl _, .refl _⟩

/-- conversion is symmetric. -/
theorem Conv.symm {t u} : Conv t u → Conv u t := fun ⟨v, a, b⟩ => ⟨v, b, a⟩

/-- conversion is transitive. -/
theorem Conv.trans {t u v} : Conv t u → Conv u v → Conv t v := by
  intro ⟨a, ta, ua⟩ ⟨b, ub, vb⟩
  obtain ⟨c, ac, bc⟩ := Red.confluent ua ub
  exact ⟨c, ta.trans ac, vb.trans bc⟩

/-- a reduction is a conversion. -/
theorem Red.conv {t u} (h : Red t u) : Conv t u := ⟨u, h, .refl _⟩

/-- a single step is a conversion. -/
theorem Par.conv {t u} (h : Par t u) : Conv t u := (Red.one h).conv

/-- reduction is stable under substitution. -/
theorem Red.subst {t u} (h : Red t u) (σ : Sub) : Red (t.subst σ) (u.subst σ) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (s.subst fun _ => Par.rfl' _) ih

/-- conversion is stable under substitution. -/
theorem Conv.subst {t u} : Conv t u → ∀ σ : Sub, Conv (t.subst σ) (u.subst σ) :=
  fun ⟨v, a, b⟩ σ => ⟨v.subst σ, a.subst σ, b.subst σ⟩

/-- a congruence in one argument lifts to reductions. -/
theorem Red.map {f : Tm → Tm} (congruent : ∀ {t u}, Par t u → Par (f t) (f u))
    {t u} (h : Red t u) : Red (f t) (f u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (congruent s) ih

/-- a congruence in one argument lifts to conversion. -/
theorem Conv.map {f : Tm → Tm} (congruent : ∀ {t u}, Par t u → Par (f t) (f u))
    {t u} : Conv t u → Conv (f t) (f u) :=
  fun ⟨v, a, b⟩ => ⟨f v, a.map congruent, b.map congruent⟩

/-- conversion of the function and the argument of an application. -/
theorem Conv.app {k f f' a a'} (hf : Conv f f') (ha : Conv a a') :
    Conv (.app k f a) (.app k f' a') :=
  (hf.map (f := fun t => .app k t a) fun s => .app s (Par.rfl' _)).trans
    (ha.map (f := fun t => .app k f' t) fun s => .app (Par.rfl' _) s)

/-- conversion of the argument of an instantiation. -/
theorem Conv.inst_argument (body : Tm) {a a'} (h : Conv a a') :
    Conv (body.inst a) (body.inst a') :=
  h.map (f := body.inst) fun s => (Par.rfl' body).inst s

/-- the booleans are closed normal forms. -/
theorem Red.from_tt {u} (h : Red .tt u) : u = .tt := by
  generalize e : Tm.tt = t at h
  induction h with
  | refl => rfl
  | step s _ ih => subst e; cases s; exact ih rfl

/-- the false boolean is a normal form. -/
theorem Red.from_ff {u} (h : Red .ff u) : u = .ff := by
  generalize e : Tm.ff = t at h
  induction h with
  | refl => rfl
  | step s _ ih => subst e; cases s; exact ih rfl

/-- true and false are distinct. -/
theorem Conv.tt_ne_ff : ¬ Conv .tt .ff := fun ⟨_, a, b⟩ =>
  Tm.noConfusion (a.from_tt.symm.trans b.from_ff)

/-- the shape of a term and its immediate parts, for the rigid formers. -/
def Tm.head : Tm → Option (Nat × Nat × List Tm)
  | .sort i => some (0, i, [])
  | .pi k a b => some (1, if k then 1 else 0, [a, b])
  | .bool => some (2, 0, [])
  | .tt => some (3, 0, [])
  | .ff => some (4, 0, [])
  | .nat => some (5, 0, [])
  | .zero => some (6, 0, [])
  | .succ n => some (7, 0, [n])
  | .void => some (8, 0, [])
  | .id a x y => some (9, 0, [a, x, y])
  | .refl x => some (10, 0, [x])
  | .wty a b => some (11, 0, [a, b])
  | .sup a f => some (12, 0, [a, f])
  | _ => none

/-- lists related member by member. -/
inductive All₂ (R : Tm → Tm → Prop) : List Tm → List Tm → Prop where
  | nil : All₂ R [] []
  | cons {x y xs ys} : R x y → All₂ R xs ys → All₂ R (x :: xs) (y :: ys)

/-- one step keeps a rigid head and reduces the parts. -/
theorem Par.head {t u c n parts} (step : Par t u) (rigid : t.head = some (c, n, parts)) :
    ∃ parts', u.head = some (c, n, parts') ∧ All₂ Par parts parts' := by
  cases step <;> simp only [Tm.head, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at rigid
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := rigid
    refine ⟨_, rfl, ?_⟩
    repeat' constructor
    all_goals assumption

/-- reduction keeps a rigid head and reduces the parts. -/
theorem Red.head {t u} (h : Red t u) : ∀ {c n parts}, t.head = some (c, n, parts) →
    ∃ parts', u.head = some (c, n, parts') ∧ All₂ Red parts parts' := by
  induction h with
  | refl =>
      intro c n parts rigid
      refine ⟨parts, rigid, ?_⟩
      clear rigid
      induction parts with
      | nil => exact .nil
      | cons x xs ih => exact .cons (.refl _) ih
  | step s _ ih =>
      intro c n parts rigid
      obtain ⟨mid, midHead, first⟩ := s.head rigid
      obtain ⟨last, lastHead, rest⟩ := ih midHead
      refine ⟨last, lastHead, ?_⟩
      clear rigid midHead lastHead
      induction first generalizing last with
      | nil => cases rest; exact .nil
      | cons one _ more =>
          cases rest with
          | cons tail others => exact .cons (.step one tail) (more _ others)

/-- **convertible rigid terms** have the same head and convertible parts. -/
theorem Conv.head {t u c n parts d m parts'} (h : Conv t u)
    (left : t.head = some (c, n, parts)) (right : u.head = some (d, m, parts')) :
    c = d ∧ n = m ∧ All₂ Conv parts parts' := by
  obtain ⟨v, a, b⟩ := h
  obtain ⟨x, xh, xs⟩ := a.head left
  obtain ⟨y, yh, ys⟩ := b.head right
  rw [xh] at yh
  simp only [Option.some.injEq, Prod.mk.injEq] at yh
  obtain ⟨rfl, rfl, rfl⟩ := yh
  refine ⟨rfl, rfl, ?_⟩
  clear left right xh
  induction xs generalizing parts' with
  | nil => cases ys; exact .nil
  | cons one _ more =>
      cases ys with
      | cons two others => exact .cons ⟨_, one, two⟩ (more others)

end LambdaP.Pure
