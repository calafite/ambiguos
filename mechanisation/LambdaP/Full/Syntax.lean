/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

/-!
# annotated syntax of the pure target and of λP

terms carry binder marks and explicit annotations. argument lists are spines
built inside the term type, so every judgement and every proof is over one
inductive. variables are de bruijn indices.
-/

namespace LambdaP.Full

/-- terms, types and spines. a mark is true when the argument is kept at run
time. -/
inductive Tm where
  | var (index : Nat)
  | sort (level : Nat)
  | pi (kept : Bool) (domain codomain : Tm)
  | lam (kept : Bool) (domain body : Tm)
  | app (kept : Bool) (function argument : Tm)
  | letE (kept : Bool) (annotation bound body : Tm)
  | void
  | abort (carrier proof : Tm)
  | id (carrier left right : Tm)
  | refl (carrier point : Tm)
  | jElim (carrier left motive base right proof : Tm)
  | litTy
  | lit (value : Nat)
  | litCase (motive branches fallback scrutinee : Tm)
  | prim (operation : Nat) (arguments : Tm)
  | const (name : Nat)
  | byRun (fact : Nat)
  | data (family member : Nat) (params indices : Tm)
  | con (family member ctor : Nat) (params fields : Tm)
  | elim (family member : Nat) (params motives methods indices major : Tm)
  /-- a source case: the recursor of the kernel with another runtime code. -/
  | split (family member : Nat) (params motives methods indices major : Tm)
  /-- a higher-order primitive applied to all its arguments: a definition called in one step. each
  argument has a mark, as in an application. -/
  | call (operation : Nat) (marks : List Bool) (arguments : Tm)
  | nil
  | cons (head tail : Tm)
  | branch (value : Nat) (body rest : Tm)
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
  | .lam k a b => .lam k (a.rename r) (b.rename r.up)
  | .app k f a => .app k (f.rename r) (a.rename r)
  | .letE k t a b => .letE k (t.rename r) (a.rename r) (b.rename r.up)
  | .void => .void
  | .abort a e => .abort (a.rename r) (e.rename r)
  | .id a x y => .id (a.rename r) (x.rename r) (y.rename r)
  | .refl a x => .refl (a.rename r) (x.rename r)
  | .jElim a x p d y q =>
      .jElim (a.rename r) (x.rename r) (p.rename r) (d.rename r) (y.rename r) (q.rename r)
  | .litTy => .litTy
  | .lit v => .lit v
  | .litCase p bs d s => .litCase (p.rename r) (bs.rename r) (d.rename r) (s.rename r)
  | .prim o a => .prim o (a.rename r)
  | .const g => .const g
  | .byRun i => .byRun i
  | .data f m p i => .data f m (p.rename r) (i.rename r)
  | .con f m c p a => .con f m c (p.rename r) (a.rename r)
  | .elim f m p ms hs i s =>
      .elim f m (p.rename r) (ms.rename r) (hs.rename r) (i.rename r) (s.rename r)
  | .split f m p ms hs i s =>
      .split f m (p.rename r) (ms.rename r) (hs.rename r) (i.rename r) (s.rename r)
  | .call g ks a => .call g ks (a.rename r)
  | .nil => .nil
  | .cons h t => .cons (h.rename r) (t.rename r)
  | .branch v b rest => .branch v (b.rename r) (rest.rename r)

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
  | .lam k a b => .lam k (a.subst σ) (b.subst σ.up)
  | .app k f a => .app k (f.subst σ) (a.subst σ)
  | .letE k t a b => .letE k (t.subst σ) (a.subst σ) (b.subst σ.up)
  | .void => .void
  | .abort a e => .abort (a.subst σ) (e.subst σ)
  | .id a x y => .id (a.subst σ) (x.subst σ) (y.subst σ)
  | .refl a x => .refl (a.subst σ) (x.subst σ)
  | .jElim a x p d y q =>
      .jElim (a.subst σ) (x.subst σ) (p.subst σ) (d.subst σ) (y.subst σ) (q.subst σ)
  | .litTy => .litTy
  | .lit v => .lit v
  | .litCase p bs d s => .litCase (p.subst σ) (bs.subst σ) (d.subst σ) (s.subst σ)
  | .prim o a => .prim o (a.subst σ)
  | .const g => .const g
  | .byRun i => .byRun i
  | .data f m p i => .data f m (p.subst σ) (i.subst σ)
  | .con f m c p a => .con f m c (p.subst σ) (a.subst σ)
  | .elim f m p ms hs i s =>
      .elim f m (p.subst σ) (ms.subst σ) (hs.subst σ) (i.subst σ) (s.subst σ)
  | .split f m p ms hs i s =>
      .split f m (p.subst σ) (ms.subst σ) (hs.subst σ) (i.subst σ) (s.subst σ)
  | .call g ks a => .call g ks (a.subst σ)
  | .nil => .nil
  | .cons h t => .cons (h.subst σ) (t.subst σ)
  | .branch v b rest => .branch v (b.subst σ) (rest.subst σ)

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
  | succ n => simp only [Sub.up, Sub.cons, Tm.shift, Tm.subst_rename, Tm.rename_subst]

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

/-- renaming commutes with instantiation. -/
theorem Tm.rename_inst (body a : Tm) (r : Ren) :
    (body.inst a).rename r = (body.rename r.up).inst (a.rename r) := by
  unfold Tm.inst
  rw [Tm.rename_subst, Tm.subst_rename]
  congr 1
  funext n; cases n <;> rfl

/-- a shifted term ignores the new variable. -/
theorem Tm.shift_subst_cons (t a : Tm) (σ : Sub) :
    t.shift.subst (Sub.cons a σ) = t.subst σ := by
  unfold Tm.shift
  rw [Tm.subst_rename]
  rfl

/-- instantiation undoes a shift. -/
theorem Tm.shift_inst (t a : Tm) : t.shift.subst (Sub.cons a Tm.var) = t := by
  rw [Tm.shift_subst_cons, Tm.subst_var]

/-- a shifted term substituted under a binder. -/
theorem Tm.shift_subst_up (t : Tm) (σ : Sub) : t.shift.subst σ.up = (t.subst σ).shift := by
  simp only [Tm.shift, Tm.subst_rename, Tm.rename_subst]
  rfl

/-- a shifted term renamed under a binder. -/
theorem Tm.shift_rename (t : Tm) (r : Ren) : t.shift.rename r.up = (t.rename r).shift := by
  simp only [Tm.shift, Tm.rename_rename]
  rfl

/-- every free variable of the term is below the bound. -/
def Tm.Scoped : Nat → Tm → Prop
  | n, .var i => i < n
  | _, .sort _ => True
  | n, .pi _ a b => a.Scoped n ∧ b.Scoped (n + 1)
  | n, .lam _ a b => a.Scoped n ∧ b.Scoped (n + 1)
  | n, .app _ f a => f.Scoped n ∧ a.Scoped n
  | n, .letE _ t a b => t.Scoped n ∧ a.Scoped n ∧ b.Scoped (n + 1)
  | _, .void => True
  | n, .abort a e => a.Scoped n ∧ e.Scoped n
  | n, .id a x y => a.Scoped n ∧ x.Scoped n ∧ y.Scoped n
  | n, .refl a x => a.Scoped n ∧ x.Scoped n
  | n, .jElim a x p d y q =>
      a.Scoped n ∧ x.Scoped n ∧ p.Scoped n ∧ d.Scoped n ∧ y.Scoped n ∧ q.Scoped n
  | _, .litTy => True
  | _, .lit _ => True
  | n, .litCase p bs d s => p.Scoped n ∧ bs.Scoped n ∧ d.Scoped n ∧ s.Scoped n
  | n, .prim _ a | n, .call _ _ a => a.Scoped n
  | _, .const _ => True
  | _, .byRun _ => True
  | n, .data _ _ p i => p.Scoped n ∧ i.Scoped n
  | n, .con _ _ _ p a => p.Scoped n ∧ a.Scoped n
  | n, .elim _ _ p ms hs i s | n, .split _ _ p ms hs i s =>
      p.Scoped n ∧ ms.Scoped n ∧ hs.Scoped n ∧ i.Scoped n ∧ s.Scoped n
  | _, .nil => True
  | n, .cons h t => h.Scoped n ∧ t.Scoped n
  | n, .branch _ b rest => b.Scoped n ∧ rest.Scoped n

/-- substitutions which agree below the bound under a binder. -/
theorem Sub.up_agree {n : Nat} {σ τ : Sub} (agree : ∀ i, i < n → σ i = τ i) :
    ∀ i, i < n + 1 → σ.up i = τ.up i := by
  intro i small
  cases i with
  | zero => rfl
  | succ i => exact congrArg Tm.shift (agree i (by omega))

/-- a substitution only matters on the free variables. -/
theorem Tm.subst_scoped (t : Tm) : ∀ (n : Nat) (σ τ : Sub), t.Scoped n →
    (∀ i, i < n → σ i = τ i) → t.subst σ = t.subst τ := by
  induction t with
  | var i => intro n σ τ bound agree; exact agree i bound
  | sort | void | litTy | lit | const | byRun | nil => intros; rfl
  | pi k a b iha ihb | lam k a b iha ihb =>
      intro n σ τ bound agree
      simp only [Tm.subst, iha n σ τ bound.1 agree,
        ihb (n + 1) σ.up τ.up bound.2 (Sub.up_agree agree)]
  | app k f a ih₁ ih₂ =>
      intro n σ τ bound agree
      simp only [Tm.subst, ih₁ n σ τ bound.1 agree, ih₂ n σ τ bound.2 agree]
  | letE k t a b iht iha ihb =>
      intro n σ τ bound agree
      simp only [Tm.subst, iht n σ τ bound.1 agree, iha n σ τ bound.2.1 agree,
        ihb (n + 1) σ.up τ.up bound.2.2 (Sub.up_agree agree)]
  | abort a e ih₁ ih₂ | refl a e ih₁ ih₂ | data _ _ a e ih₁ ih₂ | cons a e ih₁ ih₂
  | branch _ a e ih₁ ih₂ | con _ _ _ a e ih₁ ih₂ =>
      intro n σ τ bound agree
      simp only [Tm.subst, ih₁ n σ τ bound.1 agree, ih₂ n σ τ bound.2 agree]
  | id a x y ih₁ ih₂ ih₃ =>
      intro n σ τ bound agree
      simp only [Tm.subst, ih₁ n σ τ bound.1 agree, ih₂ n σ τ bound.2.1 agree,
        ih₃ n σ τ bound.2.2 agree]
  | jElim a x p d y q ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
      intro n σ τ bound agree
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := bound
      simp only [Tm.subst, ih₁ n σ τ h₁ agree, ih₂ n σ τ h₂ agree, ih₃ n σ τ h₃ agree,
        ih₄ n σ τ h₄ agree, ih₅ n σ τ h₅ agree, ih₆ n σ τ h₆ agree]
  | litCase p bs d s ih₁ ih₂ ih₃ ih₄ =>
      intro n σ τ bound agree
      obtain ⟨h₁, h₂, h₃, h₄⟩ := bound
      simp only [Tm.subst, ih₁ n σ τ h₁ agree, ih₂ n σ τ h₂ agree, ih₃ n σ τ h₃ agree,
        ih₄ n σ τ h₄ agree]
  | prim o a ih =>
      intro n σ τ bound agree
      simp only [Tm.subst, ih n σ τ bound agree]
  | call g ks a ih =>
      intro n σ τ bound agree
      simp only [Tm.subst, ih n σ τ bound agree]
  | elim f m p ms hs i s ih₁ ih₂ ih₃ ih₄ ih₅ =>
      intro n σ τ bound agree
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bound
      simp only [Tm.subst, ih₁ n σ τ h₁ agree, ih₂ n σ τ h₂ agree, ih₃ n σ τ h₃ agree,
        ih₄ n σ τ h₄ agree, ih₅ n σ τ h₅ agree]
  | split f m p ms hs i s ih₁ ih₂ ih₃ ih₄ ih₅ =>
      intro n σ τ bound agree
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bound
      simp only [Tm.subst, ih₁ n σ τ h₁ agree, ih₂ n σ τ h₂ agree, ih₃ n σ τ h₃ agree,
        ih₄ n σ τ h₄ agree, ih₅ n σ τ h₅ agree]

/-- a spine built from its members, not a variable standing for one. -/
def Tm.IsSpine : Tm → Prop
  | .nil => True
  | .cons _ t => t.IsSpine
  | _ => False

/-- substitution keeps a spine a spine. -/
theorem Tm.IsSpine.subst {s : Tm} (h : s.IsSpine) (σ : Sub) : (s.subst σ).IsSpine := by
  induction s with
  | nil => trivial
  | cons a t _ ih => exact ih h
  | _ => exact h.elim

/-- a full argument tuple for a list of marks: a spine with one member for each mark. -/
def Tm.Fits : List Bool → Tm → Prop
  | [], .nil => True
  | _ :: ks, .cons _ t => t.Fits ks
  | _, _ => False

/-- a full argument tuple is a spine. -/
theorem Tm.Fits.isSpine {ks : List Bool} {s : Tm} (h : s.Fits ks) : s.IsSpine := by
  induction ks generalizing s with
  | nil => cases s <;> first | trivial | exact h.elim
  | cons k ks ih =>
      cases s with
      | cons x t => exact ih (s := t) h
      | _ => exact h.elim

/-- renaming keeps the number of arguments. -/
theorem Tm.Fits.rename {ks : List Bool} {s : Tm} (h : s.Fits ks) (r : Ren) :
    (s.rename r).Fits ks := by
  induction ks generalizing s with
  | nil => cases s <;> first | trivial | exact h.elim
  | cons k ks ih =>
      cases s with
      | cons x t => exact ih (s := t) h
      | _ => exact h.elim

/-- substitution keeps the number of arguments. -/
theorem Tm.Fits.subst {ks : List Bool} {s : Tm} (h : s.Fits ks) (σ : Sub) :
    (s.subst σ).Fits ks := by
  induction ks generalizing s with
  | nil => cases s <;> first | trivial | exact h.elim
  | cons k ks ih =>
      cases s with
      | cons x t => exact ih (s := t) h
      | _ => exact h.elim

/-- the substitution which a spine denotes. its last member is the variable
zero, and other variables are left alone. -/
def Tm.spineSub : Tm → Sub → Sub
  | .cons h t, σ => t.spineSub (Sub.cons h σ)
  | _, σ => σ

/-- the number of members of a spine. -/
def Tm.length : Tm → Nat
  | .cons _ t => t.length + 1
  | _ => 0

/-- the branch of a literal in a branch list. -/
def Tm.find : Tm → Nat → Option Tm
  | .branch v body rest, wanted => if v = wanted then some body else rest.find wanted
  | _, _ => none

/-- the closed default of a substitution built from a spine. being closed, it is
left alone by renaming and substitution, so instantiating a declaration needs
no scoping side condition. -/
abbrev blank : Sub := fun _ => .void

/-- instantiates a term over a telescope with the members of a spine. -/
abbrev Tm.instSpine (t spine : Tm) : Tm := t.subst (spine.spineSub blank)

/-- a finite branch table with a single entry for each explicit label. -/
def Tm.IsBranches : Tm → Prop
  | .nil => True
  | .branch v _ rest => rest.find v = none ∧ rest.IsBranches
  | _ => False

/-- the members of a spine as a list, outermost first. -/
def Tm.toList : Tm → List Tm
  | .cons h t => h :: t.toList
  | _ => []

/-- a spine from a list. -/
def Tm.ofList : List Tm → Tm
  | [] => .nil
  | h :: t => .cons h (Tm.ofList t)

/-- the substitution of a spine commutes with substitution, on the variables
which the spine binds. -/
theorem Tm.spineSub_subst (s : Tm) : s.IsSpine → ∀ (σ : Sub) (base base' : Sub) (bound : Nat),
    (∀ i, i < bound → (base i).subst σ = base' i) →
    ∀ i, i < bound + s.length → (s.spineSub base i).subst σ = (s.subst σ).spineSub base' i := by
  induction s with
  | cons h t _ iht =>
      intro spine σ base base' bound agree i small
      simp only [Tm.spineSub, Tm.subst, Tm.length] at small ⊢
      refine iht spine σ (Sub.cons h base) (Sub.cons (h.subst σ) base') (bound + 1) ?_ i
        (by omega)
      intro j lt
      cases j with
      | zero => rfl
      | succ j => exact agree j (by omega)
  | nil =>
      intro _ σ base base' bound agree i small
      exact agree i small
  | _ => intro spine; exact spine.elim

end LambdaP.Full
