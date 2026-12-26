/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

/-!
# syntax of the pure target

predicative type theory with relevance marks, local definitions, booleans,
natural numbers, the empty type, identity and well-founded trees. variables are
de bruijn indices. eliminators take their motive and methods as ordinary terms,
so the only binders are products, abstractions and local definitions.
-/

namespace LambdaP.Pure

/-- terms and types. the mark of a product, abstraction, application or local
definition is true when the argument is kept at run time. -/
inductive Tm where
  | var (index : Nat)
  | sort (level : Nat)
  | pi (kept : Bool) (domain codomain : Tm)
  | lam (kept : Bool) (body : Tm)
  | app (kept : Bool) (function argument : Tm)
  | letE (kept : Bool) (bound body : Tm)
  | bool
  | tt
  | ff
  | boolElim (motive whenTrue whenFalse scrutinee : Tm)
  | nat
  | zero
  | succ (previous : Tm)
  | natElim (motive whenZero whenSucc scrutinee : Tm)
  | void
  | abort (proof : Tm)
  | id (carrier left right : Tm)
  | refl (point : Tm)
  | jElim (motive base proof : Tm)
  | wty (labels arities : Tm)
  | sup (label children : Tm)
  | wElim (motive step scrutinee : Tm)
  deriving DecidableEq

/-- renamings of variables. -/
abbrev Ren := Nat → Nat

/-- simultaneous substitutions. -/
abbrev Sub := Nat → Tm

/-- a renaming under one binder. -/
def Ren.up (r : Ren) : Ren
  | 0 => 0
  | n + 1 => r n + 1

/-- applies a renaming. -/
def Tm.rename (r : Ren) : Tm → Tm
  | .var n => .var (r n)
  | .sort i => .sort i
  | .pi k a b => .pi k (a.rename r) (b.rename r.up)
  | .lam k b => .lam k (b.rename r.up)
  | .app k f a => .app k (f.rename r) (a.rename r)
  | .letE k a b => .letE k (a.rename r) (b.rename r.up)
  | .bool => .bool
  | .tt => .tt
  | .ff => .ff
  | .boolElim p t f b => .boolElim (p.rename r) (t.rename r) (f.rename r) (b.rename r)
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ (n.rename r)
  | .natElim p z s n => .natElim (p.rename r) (z.rename r) (s.rename r) (n.rename r)
  | .void => .void
  | .abort e => .abort (e.rename r)
  | .id a x y => .id (a.rename r) (x.rename r) (y.rename r)
  | .refl x => .refl (x.rename r)
  | .jElim p d q => .jElim (p.rename r) (d.rename r) (q.rename r)
  | .wty a b => .wty (a.rename r) (b.rename r)
  | .sup a f => .sup (a.rename r) (f.rename r)
  | .wElim p s w => .wElim (p.rename r) (s.rename r) (w.rename r)

/-- moves a term under one more binder. -/
abbrev Tm.shift (t : Tm) : Tm := t.rename Nat.succ

/-- a substitution extended with a term for the variable zero. -/
def Sub.cons (t : Tm) (σ : Sub) : Sub
  | 0 => t
  | n + 1 => σ n

/-- a substitution under one binder. -/
def Sub.up (σ : Sub) : Sub := Sub.cons (.var 0) fun n => (σ n).shift

/-- applies a substitution. -/
def Tm.subst (σ : Sub) : Tm → Tm
  | .var n => σ n
  | .sort i => .sort i
  | .pi k a b => .pi k (a.subst σ) (b.subst σ.up)
  | .lam k b => .lam k (b.subst σ.up)
  | .app k f a => .app k (f.subst σ) (a.subst σ)
  | .letE k a b => .letE k (a.subst σ) (b.subst σ.up)
  | .bool => .bool
  | .tt => .tt
  | .ff => .ff
  | .boolElim p t f b => .boolElim (p.subst σ) (t.subst σ) (f.subst σ) (b.subst σ)
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ (n.subst σ)
  | .natElim p z s n => .natElim (p.subst σ) (z.subst σ) (s.subst σ) (n.subst σ)
  | .void => .void
  | .abort e => .abort (e.subst σ)
  | .id a x y => .id (a.subst σ) (x.subst σ) (y.subst σ)
  | .refl x => .refl (x.subst σ)
  | .jElim p d q => .jElim (p.subst σ) (d.subst σ) (q.subst σ)
  | .wty a b => .wty (a.subst σ) (b.subst σ)
  | .sup a f => .sup (a.subst σ) (f.subst σ)
  | .wElim p s w => .wElim (p.subst σ) (s.subst σ) (w.subst σ)

/-- replaces the variable zero. -/
abbrev Tm.inst (body argument : Tm) : Tm := body.subst (Sub.cons argument .var)

/-- two renamings under a binder compose. -/
theorem Ren.up_comp (r s : Ren) : (fun n => s.up (r.up n)) = Ren.up (fun n => s (r n)) := by
  funext n; cases n <;> rfl

/-- renaming twice is renaming once. -/
theorem Tm.rename_rename (t : Tm) : ∀ r s : Ren,
    (t.rename r).rename s = t.rename (fun n => s (r n)) := by
  induction t <;> intro r s <;> simp [Tm.rename, *] <;> simp [Ren.up_comp]

/-- a substitution after a renaming under a binder. -/
theorem Sub.up_ren (σ : Sub) (r : Ren) :
    (fun n => σ.up (r.up n)) = Sub.up (fun n => σ (r n)) := by
  funext n; cases n <;> rfl

/-- substituting a renamed term. -/
theorem Tm.subst_rename (t : Tm) : ∀ (r : Ren) (σ : Sub),
    (t.rename r).subst σ = t.subst (fun n => σ (r n)) := by
  induction t <;> intro r σ <;> simp [Tm.rename, Tm.subst, *] <;> simp [Sub.up_ren]

/-- a renaming after a substitution under a binder. -/
theorem Sub.ren_up (r : Ren) (σ : Sub) :
    (fun n => (σ.up n).rename r.up) = Sub.up (fun n => (σ n).rename r) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [Sub.up, Sub.cons, Tm.shift, Tm.rename_rename]
      rfl

/-- renaming a substituted term. -/
theorem Tm.rename_subst (t : Tm) : ∀ (r : Ren) (σ : Sub),
    (t.subst σ).rename r = t.subst (fun n => (σ n).rename r) := by
  induction t <;> intro r σ <;> simp [Tm.rename, Tm.subst, *] <;> simp [Sub.ren_up]

/-- two substitutions under a binder compose. -/
theorem Sub.up_comp (σ τ : Sub) :
    (fun n => (σ.up n).subst τ.up) = Sub.up (fun n => (σ n).subst τ) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [Sub.up, Sub.cons, Tm.shift, Tm.subst_rename, Tm.rename_subst]

/-- substituting twice is substituting once. -/
theorem Tm.subst_subst (t : Tm) : ∀ σ τ : Sub,
    (t.subst σ).subst τ = t.subst (fun n => (σ n).subst τ) := by
  induction t <;> intro σ τ <;> simp [Tm.subst, *] <;> simp [Sub.up_comp]

/-- the identity substitution under a binder. -/
theorem Sub.up_var : Sub.up Tm.var = Tm.var := by
  funext n; cases n <;> rfl

/-- the identity substitution changes nothing. -/
theorem Tm.subst_var (t : Tm) : t.subst Tm.var = t := by
  induction t <;> simp [Tm.subst, Sub.up_var, *]

/-- instantiating the bound variable of a lifted substitution. -/
theorem Tm.subst_up_inst (body a : Tm) (σ : Sub) :
    (body.subst σ.up).inst a = body.subst (Sub.cons a σ) := by
  unfold Tm.inst
  rw [Tm.subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [Sub.up, Sub.cons, Tm.shift, Tm.subst_rename]
      exact Tm.subst_var _

/-- substitution commutes with instantiation. -/
theorem Tm.subst_inst (body a : Tm) (σ : Sub) :
    (body.inst a).subst σ = (body.subst σ.up).inst (a.subst σ) := by
  rw [Tm.subst_up_inst]
  unfold Tm.inst
  rw [Tm.subst_subst]
  congr 1
  funext n; cases n <;> rfl

/-- a shifted term ignores the new variable. -/
theorem Tm.shift_subst_cons (t a : Tm) (σ : Sub) :
    t.shift.subst (Sub.cons a σ) = t.subst σ := by
  unfold Tm.shift
  rw [Tm.subst_rename]
  rfl

end LambdaP.Pure
