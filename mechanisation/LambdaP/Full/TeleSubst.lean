/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Flat

/-!
# closed instances of binder telescopes

substituting a valid telescope keeps it valid, a body typed under the binders
gives a typed abstraction over them, and closed spines hold in every context.
-/

namespace LambdaP.Full

variable {S : Signature} {Γ Δ Γ' : Ctx}

/-- closed spines hold in any context. -/
theorem Judg.inContextFields {s es b} (h : Judg S [] (.fields s es b)) :
    Judg S Γ (.fields s es b) := by
  have d := h.subst (SubTyped.empty (σ := .var) (Γ := Γ))
  simpa only [Form.subst, Tm.subst_var] using d

/-- the same, for equalities of spines. -/
theorem Judg.inContextEqual {s t es b} (h : Judg S [] (.fieldsEqual s t es b)) :
    Judg S Γ (.fieldsEqual s t es b) := by
  have d := h.subst (SubTyped.empty (σ := .var) (Γ := Γ))
  simpa only [Form.subst, Tm.subst_var] using d

/-- instantiating the binders of a valid telescope under a typed substitution. -/
theorem Valid.substTele {ds : List (Bool × Tm)} {σ : Sub} (t : Nat)
    (valid : Valid S Δ (LambdaP.Full.bound (ds.map Prod.snd)))
    (sub : SubTyped S (Sub.upN t σ) Δ Γ) :
    Valid S Γ (LambdaP.Full.bound ((LambdaP.Full.substTele σ t ds).map Prod.snd)) := by
  induction ds generalizing t Δ Γ with
  | nil => exact .nil
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    cases valid with
    | cons ty rest =>
      obtain ⟨i, d⟩ := ty
      refine .cons ⟨i, d.subst sub⟩ ?_
      exact ih (t + 1) rest (sub.up A)

/-- **a body under the binders gives an abstraction over them.** -/
theorem Judg.lams {ds : List (Bool × Tm)} {b B : Tm}
    (valid : Valid S Γ (LambdaP.Full.bound (ds.map Prod.snd)))
    (ty : IsType S (bindCtx ds Γ) B) (body : Judg S (bindCtx ds Γ) (.typed b B)) :
    Judg S Γ (.typed (LambdaP.Full.lams ds b) (pis ds B)) := by
  induction ds generalizing Γ with
  | nil => exact body
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    cases valid with
    | cons dom rest =>
      obtain ⟨i, domTy⟩ := dom
      rw [bindCtx_cons] at ty body
      have inner := ih (Γ := A :: Γ) rest ty body
      obtain ⟨j, codTy⟩ := rest.pis_type ty
      exact .lam domTy codTy inner

end LambdaP.Full
