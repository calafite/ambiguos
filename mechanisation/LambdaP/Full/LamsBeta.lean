/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.HypothesisEqual

/-!
# applying an abstraction over a telescope

an abstraction over a marked telescope, instantiated by a substitution and
applied to a spine, reduces to its body at the extended substitution. the
reduction is a typed equality when the spine is typed along the telescope.
-/

namespace LambdaP.Full

variable {S : Signature} {Γ Δ : Ctx}

/-- head reduction lifts through an application spine. -/
theorem Steps.apps_head {f g : Tm} (r : Steps S f g) (s : Tm) :
    ∀ (ks : List Bool), Steps S (LambdaP.Full.apps f ks s) (LambdaP.Full.apps g ks s) := by
  induction s generalizing f g with
  | cons a s _ ih =>
    intro ks
    cases ks with
    | nil => exact ih (r.app true a) []
    | cons k ks => exact ih (r.app k a) ks
  | _ => intro ks; cases ks <;> exact r

/-- **n-ary beta**: the application of an instantiated abstraction over a telescope
to a spine of the right length reduces to the body at the extended substitution. -/
theorem Steps.lams_apps (e : Tm) (ds : List (Bool × Tm)) :
    ∀ (σ : Sub) (z : Tm), z.IsSpine → z.length = ds.length →
      Steps S (LambdaP.Full.apps ((LambdaP.Full.lams ds e).subst σ) (ds.map Prod.fst) z)
        (e.subst (z.spineSub σ)) := by
  induction ds with
  | nil =>
    intro σ z sp len
    cases z <;> simp_all [Tm.IsSpine, Tm.length, LambdaP.Full.lams, LambdaP.Full.apps,
      Tm.spineSub]
    exact .refl _
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro σ z sp len
    cases z with
    | cons x s =>
      have sp' : s.IsSpine := sp
      have len' : s.length = ds.length := by simpa [Tm.length] using len
      have first : Steps S (Tm.app k ((LambdaP.Full.lams ((k, A) :: ds) e).subst σ) x)
          ((LambdaP.Full.lams ds e).subst (Sub.cons x σ)) := by
        rw [← Tm.subst_up_inst]
        exact .step .beta (.refl _)
      have lifted := first.apps_head s (ds.map Prod.fst)
      exact lifted.trans (ih (Sub.cons x σ) s sp' len')
    | nil => simp [Tm.length] at len
    | _ => exact sp.elim

/-- **n-ary beta is a typed equality** when the spine is typed along the telescope. -/
theorem Judg.lams_apps_equal {ds : List (Bool × Tm)} {e B : Tm} {σ : Sub} {z : Tm}
    (valid : Valid S Δ (LambdaP.Full.bound (ds.map Prod.snd)))
    (ty : IsType S (bindCtx ds Δ) B) (body : Judg S (bindCtx ds Δ) (.typed e B))
    (sub : SubTyped S σ Δ Γ)
    (args : Judg S Γ (.fields z (LambdaP.Full.bound (ds.map Prod.snd)) σ)) :
    Judg S Γ (.equal (LambdaP.Full.apps ((LambdaP.Full.lams ds e).subst σ) (ds.map Prod.fst) z)
      (e.subst (z.spineSub σ)) (B.subst (z.spineSub σ))) := by
  induction ds generalizing Δ Γ σ z with
  | nil =>
    cases args
    exact .reflexive (body.subst sub)
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    cases valid with
    | cons dom rest =>
      obtain ⟨i, dA⟩ := dom
      cases args with
      | cons x tail =>
        rw [bindCtx_cons] at ty body
        have inner := ih (Δ := A :: Δ) rest ty body (sub.cons x) tail
        obtain ⟨j, codTy⟩ := rest.pis_type ty
        have bodyTyped := Judg.lams rest ty body
        have bet := Judg.beta (k := k) (A := A.subst σ) (b := (LambdaP.Full.lams ds e).subst σ.up)
          (B := (pis ds B).subst σ.up) (a := _) (dA.subst sub) (codTy.subst (sub.up A))
          (bodyTyped.subst (sub.up A)) x
        rw [Tm.subst_up_inst, Tm.subst_up_inst] at bet
        have along := Judg.apps_equal (b := B) bet tail.fields_refl
        exact .trans along inner

end LambdaP.Full
