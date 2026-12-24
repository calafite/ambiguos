/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Presupposition

/-!
# replacing constants and run facts by closed terms

the translations of the paper, by witnesses, by unrolling and by auxiliary globals, are one
operation: a constant and a run proof are replaced by closed terms. the terms are closed, so nothing
is captured, and the operation commutes with renaming, substitution and the operations of a
signature.
-/

set_option autoImplicit false

namespace LambdaP.Full

/-- the terms which stand for constants and for run facts. -/
structure Closing where
  name : Nat → Tm
  fact : Nat → Tm

/-- every term supplied by a closing is closed. -/
structure Closing.Closed (κ : Closing) : Prop where
  name : ∀ g, (κ.name g).Scoped 0
  fact : ∀ i, (κ.fact i).Scoped 0

/-- replaces the constants and the run facts of a term. -/
def Tm.close (κ : Closing) : Tm → Tm
  | .var n => .var n
  | .sort i => .sort i
  | .pi k a b => .pi k (a.close κ) (b.close κ)
  | .lam k a b => .lam k (a.close κ) (b.close κ)
  | .app k f a => .app k (f.close κ) (a.close κ)
  | .letE k t a b => .letE k (t.close κ) (a.close κ) (b.close κ)
  | .void => .void
  | .abort a e => .abort (a.close κ) (e.close κ)
  | .id a x y => .id (a.close κ) (x.close κ) (y.close κ)
  | .refl a x => .refl (a.close κ) (x.close κ)
  | .jElim a x p d y q =>
      .jElim (a.close κ) (x.close κ) (p.close κ) (d.close κ) (y.close κ) (q.close κ)
  | .litTy => .litTy
  | .lit v => .lit v
  | .litCase p bs d s => .litCase (p.close κ) (bs.close κ) (d.close κ) (s.close κ)
  | .prim o a => .prim o (a.close κ)
  | .const g => κ.name g
  | .byRun i => κ.fact i
  | .data f m p i => .data f m (p.close κ) (i.close κ)
  | .con f m c p a => .con f m c (p.close κ) (a.close κ)
  | .elim f m p ms hs i s =>
      .elim f m (p.close κ) (ms.close κ) (hs.close κ) (i.close κ) (s.close κ)
  | .split f m p ms hs i s =>
      .split f m (p.close κ) (ms.close κ) (hs.close κ) (i.close κ) (s.close κ)
  | .call g ks a => .call g ks (a.close κ)
  | .nil => .nil
  | .cons h t => .cons (h.close κ) (t.close κ)
  | .branch v b rest => .branch v (b.close κ) (rest.close κ)

/-- a substitution with every component translated. -/
def Sub.close (κ : Closing) (σ : Sub) : Sub := fun n => (σ n).close κ

/-- a telescope entry with its type translated. -/
def Entry.close (κ : Closing) (e : Entry) : Entry := ⟨e.kept, e.type.close κ, e.binds⟩

/-- a marked telescope with its types translated. -/
def closeTele (κ : Closing) (tele : List (Bool × Tm)) : List (Bool × Tm) :=
  tele.map fun d => (d.1, d.2.close κ)

/-- a context with its types translated. -/
def closeCtx (κ : Closing) (Γ : Ctx) : Ctx := Γ.map (Tm.close κ)

/-- a judgement form with every term translated, the telescope included. -/
def Form.close (κ : Closing) : Form → Form
  | .typed t A => .typed (t.close κ) (A.close κ)
  | .equal t u A => .equal (t.close κ) (u.close κ) (A.close κ)
  | .fields s es b => .fields (s.close κ) (es.map (Entry.close κ)) (b.close κ)
  | .fieldsEqual s s' es b =>
      .fieldsEqual (s.close κ) (s'.close κ) (es.map (Entry.close κ)) (b.close κ)

variable {κ : Closing}

/-- a closed term is scoped in every context. -/
theorem Tm.Scoped.mono {t : Tm} {n m : Nat} (h : t.Scoped n) (le : n ≤ m) : t.Scoped m := by
  induction t generalizing n m <;> simp only [Tm.Scoped] at *
  case var => omega
  case pi _ _ _ iha ihb => exact ⟨iha h.1 le, ihb h.2 (by omega)⟩
  case lam _ _ _ iha ihb => exact ⟨iha h.1 le, ihb h.2 (by omega)⟩
  case letE _ _ _ _ iht iha ihb => exact ⟨iht h.1 le, iha h.2.1 le, ihb h.2.2 (by omega)⟩
  all_goals grind

/-- translation keeps the free variables. -/
theorem Tm.close_scoped (c : κ.Closed) {t : Tm} {n : Nat} (h : t.Scoped n) :
    (t.close κ).Scoped n := by
  induction t generalizing n <;> simp only [Tm.close, Tm.Scoped] at *
  case const g => exact (c.name g).mono (Nat.zero_le _)
  case byRun i => exact (c.fact i).mono (Nat.zero_le _)
  all_goals grind

/-- translation commutes with renaming. -/
theorem Tm.close_rename (c : κ.Closed) (t : Tm) (r : Ren) :
    (t.rename r).close κ = (t.close κ).rename r := by
  induction t generalizing r <;> simp only [Tm.close, Tm.rename, *]
  case const g => exact (closed_rename (c.name g) r).symm
  case byRun i => exact (closed_rename (c.fact i) r).symm

/-- translation commutes with moving under a binder. -/
theorem Tm.close_shift (c : κ.Closed) (t : Tm) : t.shift.close κ = (t.close κ).shift :=
  Tm.close_rename c t _

/-- translating an extended substitution. -/
theorem Sub.close_cons (a : Tm) (σ : Sub) :
    (Sub.cons a σ).close κ = Sub.cons (a.close κ) (σ.close κ) := by
  funext n; cases n <;> rfl

/-- translating a substitution under a binder. -/
theorem Sub.close_up (c : κ.Closed) (σ : Sub) : σ.up.close κ = (σ.close κ).up := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact Tm.close_shift c _

/-- translating a substitution under several binders. -/
theorem Sub.close_upN (c : κ.Closed) (n : Nat) (σ : Sub) :
    (Sub.upN n σ).close κ = Sub.upN n (σ.close κ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Sub.upN]; rw [Sub.close_up c, ih]

/-- **translation commutes with substitution.** -/
theorem Tm.close_subst (c : κ.Closed) (t : Tm) (σ : Sub) :
    (t.subst σ).close κ = (t.close κ).subst (σ.close κ) := by
  induction t generalizing σ <;> simp only [Tm.close, Tm.subst, Sub.close_up c, *]
  case const g => exact (closed_subst (c.name g) _).symm
  case byRun i => exact (closed_subst (c.fact i) _).symm
  case var => rfl

/-- translation commutes with instantiation. -/
theorem Tm.close_inst (c : κ.Closed) (b a : Tm) :
    (b.inst a).close κ = (b.close κ).inst (a.close κ) := by
  unfold Tm.inst
  rw [Tm.close_subst c, Sub.close_cons]
  rfl

/-- a spine stays a spine. -/
theorem Tm.IsSpine.close {s : Tm} (h : s.IsSpine) (κ : Closing) : (s.close κ).IsSpine := by
  induction s with
  | nil => trivial
  | cons a t _ ih => exact ih h
  | _ => exact h.elim

/-- a full argument tuple stays full. -/
theorem Tm.Fits.close {ks : List Bool} {s : Tm} (h : s.Fits ks) (κ : Closing) :
    (s.close κ).Fits ks := by
  induction ks generalizing s with
  | nil => cases s <;> first | trivial | exact h.elim
  | cons k ks ih =>
    cases s with
    | cons x t => exact ih (s := t) h
    | _ => exact h.elim

/-- the closed default is not affected. -/
theorem blank_close : Sub.close κ blank = blank := rfl

/-- a translated spine gives the translated substitution. -/
theorem spineSub_close (s : Tm) (h : s.IsSpine) (b : Sub) :
    (s.spineSub b).close κ = (s.close κ).spineSub (b.close κ) := by
  induction s generalizing b with
  | nil => rfl
  | cons a t _ ih =>
    simp only [Tm.spineSub, Tm.close]
    rw [ih h, Sub.close_cons]
  | _ => exact h.elim

/-- translation commutes with instantiating a telescope entry. -/
theorem instSpine_close (c : κ.Closed) (t s : Tm) (h : s.IsSpine) :
    (t.instSpine s).close κ = (t.close κ).instSpine (s.close κ) := by
  unfold Tm.instSpine
  rw [Tm.close_subst c, spineSub_close s h, blank_close]

/-- translation commutes with applying to a spine. -/
theorem apps_close (s : Tm) (h : s.IsSpine) (f : Tm) (ks : List Bool) :
    (apps f ks s).close κ = apps (f.close κ) ks (s.close κ) := by
  induction s generalizing f ks with
  | nil => cases ks <;> simp [apps, Tm.close]
  | cons a t _ ih => cases ks <;> simp only [apps, Tm.close] <;> exact ih h _ _
  | _ => exact h.elim

/-- translating a product over a telescope. -/
theorem pis_close (tele : List (Bool × Tm)) (b : Tm) :
    (pis tele b).close κ = pis (closeTele κ tele) (b.close κ) := by
  induction tele with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨k, a⟩ := d
    simp only [pis, Tm.close, closeTele, List.map_cons] at *
    rw [ih]

/-- translating an abstraction over a telescope. -/
theorem lams_close (tele : List (Bool × Tm)) (b : Tm) :
    (lams tele b).close κ = lams (closeTele κ tele) (b.close κ) := by
  induction tele with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨k, a⟩ := d
    simp only [lams, Tm.close, closeTele, List.map_cons] at *
    rw [ih]

/-- variables are not affected. -/
theorem varSpine_close (n offset : Nat) : (varSpine n offset).close κ = varSpine n offset := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [varSpine, Tm.close, ih]

/-- a member of a translated spine. -/
theorem get_close (s : Tm) (n : Nat) (m : Tm) (h : s.get n = some m) :
    (s.close κ).get n = some (m.close κ) := by
  induction s generalizing n with
  | cons a t _ ih =>
    cases n with
    | zero => cases h; rfl
    | succ n => exact ih n h
  | _ => cases h

/-- a member of a translated spine, both ways. -/
theorem get_close_spine (s : Tm) (h : s.IsSpine) (n : Nat) :
    (s.close κ).get n = (s.get n).map (Tm.close κ) := by
  induction s generalizing n with
  | nil => rfl
  | cons a t _ ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih h n
  | _ => exact h.elim

/-- the branch of a literal after translation. -/
theorem find_close (s : Tm) (h : s.IsBranches) (v : Nat) :
    (s.close κ).find v = (s.find v).map (Tm.close κ) := by
  induction s with
  | nil => rfl
  | branch w b t _ ih =>
    simp only [Tm.close, Tm.find]
    split
    · rfl
    · exact ih h.2
  | _ => exact h.elim

/-- a branch list stays a branch list. -/
theorem Tm.IsBranches.close {s : Tm} (h : s.IsBranches) (κ : Closing) :
    (s.close κ).IsBranches := by
  induction s with
  | nil => trivial
  | branch v b t _ ih => exact ⟨by rw [find_close _ h.2, h.1]; rfl, ih h.2⟩
  | _ => exact h.elim

/-- the tree read by a primitive table contains no constant, so it is not affected. -/
theorem skeleton_close (t : Tm) (k : Skeleton) (h : t.skeleton = some k) :
    (t.close κ).skeleton = some k := by
  induction t generalizing k with
  | lit | nil => exact h
  | con f j c p a _ ih =>
    simp only [Tm.skeleton, Option.map_eq_some_iff] at h
    obtain ⟨k', h', rfl⟩ := h
    simp [Tm.close, Tm.skeleton, ih k' h']
  | cons a t iha iht =>
    simp only [Tm.skeleton, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, e⟩ := h
    cases e
    simp [Tm.close, Tm.skeleton, iha u hu, iht v hv]
  | _ => cases h

/-- the ordinary fields of a translated tuple. -/
theorem fieldSub_close (es : List Entry) (a : Tm) (h : a.IsSpine) (b : Sub) :
    (fieldSub es a b).close κ = fieldSub es (a.close κ) (b.close κ) := by
  induction es generalizing a b with
  | nil => rfl
  | cons e es ih =>
    cases a <;> try exact h.elim
    case nil => rfl
    case cons x t =>
      simp only [fieldSub, Tm.close]
      rw [ih t h]
      congr 1
      cases e.binds with
      | true => exact Sub.close_cons _ _
      | false => rfl

/-- a closing changes nothing in a term whose names it fixes. -/
def Fixed (κ : Closing) (t : Tm) : Prop := t.close κ = t

/-- a lookup in a translated context. -/
theorem Lookup.close (c : κ.Closed) {Γ n A} (h : Lookup Γ n A) :
    Lookup (closeCtx κ Γ) n (A.close κ) := by
  induction h with
  | here => rw [Tm.close_shift c]; exact .here
  | there _ ih => rw [Tm.close_shift c]; exact .there ih

end LambdaP.Full
