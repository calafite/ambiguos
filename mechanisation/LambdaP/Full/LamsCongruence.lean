/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.HypothesisTerm

/-!
# congruence for abstractions over telescopes

two telescopes of binder types which are equal one by one give equal
abstractions, equal substitutions give equal instances of a telescope, and
application of equal functions to equal spines is equal.
-/

namespace LambdaP.Full

/-- two telescopes of marked types, equal binder by binder. -/
inductive TeleEq (S : Signature) : Ctx → List (Bool × Tm) → List (Bool × Tm) → Prop where
  /-- the empty telescopes are equal. -/
  | nil {Γ} : TeleEq S Γ [] []
  /-- equal first binders and equal remaining telescopes. -/
  | cons {Γ k A A' i ds ds'} : Judg S Γ (.equal A A' (.sort i)) →
      TeleEq S (A :: Γ) ds ds' → TeleEq S Γ ((k, A) :: ds) ((k, A') :: ds')

variable {S : Signature} {Γ Δ : Ctx}

/-- **equal bodies under equal telescopes give equal abstractions.** -/
theorem Judg.lamsCong {ds ds' : List (Bool × Tm)} {b b' B : Tm}
    (eq : TeleEq S Γ ds ds') :
    Valid S Γ (LambdaP.Full.bound (ds.map Prod.snd)) →
    IsType S (bindCtx ds Γ) B → Judg S (bindCtx ds Γ) (.equal b b' B) →
    Judg S Γ (.equal (LambdaP.Full.lams ds b) (LambdaP.Full.lams ds' b') (pis ds B)) := by
  induction eq with
  | nil => intro _ _ body; exact body
  | @cons Γ k A A' i ds ds' dom rest ih =>
    intro valid ty body
    cases valid with
    | cons _ vrest =>
      rw [bindCtx_cons] at ty body
      have inner := ih vrest ty body
      obtain ⟨j, codTy⟩ := vrest.pis_type ty
      exact .lamCong dom codTy inner

/-- equal substitutions stay equal under a telescope of binders. -/
theorem SubEqual.tele {σ τ : Sub} (ds : List (Bool × Tm)) (t : Nat)
    (sub : SubEqual S (Sub.upN t σ) (Sub.upN t τ) Δ Γ) :
    SubEqual S (Sub.upN (t + ds.length) σ) (Sub.upN (t + ds.length) τ)
      ((ds.map Prod.snd).reverse ++ Δ) (((substTele σ t ds).map Prod.snd).reverse ++ Γ) := by
  induction ds generalizing t Δ Γ with
  | nil => exact sub
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    have next := ih (t + 1) (sub.up A)
    rw [show t + 1 + ds.length = t + (ds.length + 1) by omega] at next
    simpa [substTele, List.reverse_cons] using next

/-- equal substitutions give equal instances of a valid telescope. -/
theorem TeleEq.substTele {σ τ : Sub} (ds : List (Bool × Tm)) (t : Nat)
    (valid : Valid S Δ (LambdaP.Full.bound (ds.map Prod.snd)))
    (sub : SubTyped S (Sub.upN t σ) Δ Γ) (eq : SubEqual S (Sub.upN t σ) (Sub.upN t τ) Δ Γ) :
    TeleEq S Γ (LambdaP.Full.substTele σ t ds) (LambdaP.Full.substTele τ t ds) := by
  induction ds generalizing t Δ Γ with
  | nil => exact .nil
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    cases valid with
    | cons ty rest =>
      obtain ⟨i, d⟩ := ty
      have dom := d.functional sub eq
      simp only [Functional, Tm.subst] at dom
      exact .cons dom (ih (t + 1) rest (sub.up A) (eq.up A))

/-- application of equal functions to equal spines through a product telescope. -/
theorem Judg.apps_equal {ds : List (Bool × Tm)} {s s' σ t t' b}
    (fn : Judg S Γ (.equal t t' ((pis ds b).subst σ)))
    (args : Judg S Γ (.fieldsEqual s s' (LambdaP.Full.bound (ds.map Prod.snd)) σ)) :
    Judg S Γ (.equal (LambdaP.Full.apps t (ds.map Prod.fst) s)
      (LambdaP.Full.apps t' (ds.map Prod.fst) s') (b.subst (s.spineSub σ))) := by
  induction ds generalizing s s' σ t t' with
  | nil => cases args; exact fn
  | cons a ds ih =>
      obtain ⟨k, A⟩ := a
      cases args with
      | consEq x rest =>
          have applied := Judg.appCong (k := k) (A := A.subst σ)
            (B := (pis ds b).subst σ.up) fn x
          rw [Tm.subst_up_inst] at applied
          exact ih applied rest

/-- applying the domain variables to equal renamed fields gives equal bodies. -/
theorem apply_domains_equal {ds : List (Bool × Tm)} {r : Ren} {x y b}
    (valid : Valid S Δ (bound (ds.map Prod.snd)))
    (move : RenTyped r Δ Γ) (eq : Judg S Γ (.equal x y ((pis ds b).rename r))) :
    Judg S (bindCtx (renameTele r 0 ds) Γ)
      (.equal (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (apps (y.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (b.rename (Ren.upN ds.length r))) := by
  let σ : Sub := fun i => .var (r i + ds.length)
  have args : Judg S (bindCtx ds Δ) (.fields (varSpine ds.length 0)
      (bound (ds.map Prod.snd)) (fun i => .var (i + ds.length))) := by
    have idRen := RenTyped.over (bindCtx ds Δ) []
    have h := valid.variables (k := 0) (b := fun i => .var (i + ds.length)) idRen
      (by intro i _; rw [List.length_map, Nat.zero_add, Nat.add_comm])
    rw [List.length_map] at h
    exact h
  have actual := args.rename (valid.under move).2
  simp only [Form.rename, varSpine_rename _ _ _ (Nat.le_refl _), Tm.rename, Ren.upN_old]
    at actual
  have shifted := eq.rename (RenTyped.over Γ ((renameTele r 0 ds).map Prod.snd).reverse)
  simp only [Form.rename, List.length_reverse, List.length_map, renameTele_length,
    Tm.rename_rename] at shifted
  rw [rename_eq_subst (pis ds b)] at shifted
  have out := Judg.apps_equal (σ := σ) (ds := ds) (b := b) shifted actual.fields_refl
  have same : (varSpine ds.length 0).spineSub σ =
      fun i => Tm.var (Ren.upN ds.length r i) := by
    funext i
    by_cases lt : i < ds.length
    · rw [var_base _ _ _ _ lt, upN_below_ren _ _ _ lt, Nat.zero_add]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
      have e := Tm.spine_tail (vars_spine ds.length 0) σ j
      rw [length_vars] at e
      rw [Nat.add_comm ds.length j, e, Ren.upN_old]
  rw [same, ← rename_eq_subst] at out
  exact out

end LambdaP.Full
