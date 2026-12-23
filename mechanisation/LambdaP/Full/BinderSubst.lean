/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.LamsBeta

/-!
# reading the binder of a recursion hypothesis at the declaration

the binder of a recursion hypothesis is written with renamed domains over the
fields of the method. instantiated at a substitution which agrees with the
declaration, it is the product over the instantiated domains.
-/

namespace LambdaP.Full

variable {S : Signature}

/-- substitutions that agree below a bound agree under any number of binders. -/
theorem Sub.upN_agree {σ τ : Sub} {L : Nat} (agree : ∀ i, i < L → σ i = τ i) :
    ∀ t i, i < L + t → Sub.upN t σ i = Sub.upN t τ i := by
  intro t
  induction t with
  | zero => exact agree
  | succ t ih => exact Sub.up_agree ih

/-- renaming under binders, then substituting under binders, is one substitution. -/
theorem upN_ren (β : Sub) (r : Ren) (t : Nat) :
    (fun i => Sub.upN t β (Ren.upN t r i)) = Sub.upN t (fun m => β (r m)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Sub.upN, Ren.upN]
    rw [Sub.up_ren, ih]

/-- a renamed term at a substitution agreeing with the renaming below the scope. -/
theorem subst_rename_upN {A : Tm} {L t : Nat} {β σ : Sub} {r : Ren} (inside : A.Scoped (L + t))
    (agree : ∀ i, i < L → β (r i) = σ i) :
    (A.rename (Ren.upN t r)).subst (Sub.upN t β) = A.subst (Sub.upN t σ) := by
  rw [Tm.subst_rename, upN_ren]
  exact Tm.subst_scoped A (L + t) _ _ inside (Sub.upN_agree agree t)

/-- every domain of a telescope is scoped over the context and its predecessors. -/
def TeleScoped (L : Nat) : Nat → List (Bool × Tm) → Prop
  | _, [] => True
  | t, (_, A) :: ds => A.Scoped (L + t) ∧ TeleScoped L (t + 1) ds

/-- moving one binder of the context into the offset. -/
theorem TeleScoped.shift {L : Nat} {ds : List (Bool × Tm)} :
    ∀ {t}, TeleScoped (L + 1) t ds → TeleScoped L (t + 1) ds := by
  induction ds with
  | nil => intro _ _; trivial
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro t h
    refine ⟨?_, ih h.2⟩
    have := h.1
    rwa [show L + 1 + t = L + (t + 1) by omega] at this

/-- a valid telescope of binder types is scoped. -/
theorem Valid.scoped {ds : List (Bool × Tm)} :
    ∀ {Δ : Ctx}, Valid S Δ (LambdaP.Full.bound (ds.map Prod.snd)) →
      TeleScoped Δ.length 0 ds := by
  induction ds with
  | nil => intro _ _; trivial
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro Δ h
    cases h with
    | cons ty rest =>
      obtain ⟨i, d⟩ := ty
      refine ⟨d.scoped, ?_⟩
      have next := ih rest
      exact TeleScoped.shift (by simpa using next)

/-- a spine instantiated under binders and then at a chain of arguments. -/
theorem subst_up_cons {σ b b₂ : Sub} (x : Tm)
    (hb : ∀ A : Tm, (A.subst σ).subst b = A.subst b₂) :
    ∀ A : Tm, (A.subst σ.up).subst (Sub.cons x b) = A.subst (Sub.cons x b₂) := by
  intro A
  rw [Tm.subst_subst]
  have same : (fun n => (σ.up n).subst (Sub.cons x b)) = Sub.cons x b₂ := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      show (Tm.rename Nat.succ (σ n)).subst (Sub.cons x b) = b₂ n
      rw [Tm.subst_rename]
      exact hb (.var n)
  rw [same]

/-- the closing substitution of a spine of arguments read under the binders. -/
theorem subst_chain (σ : Sub) : ∀ (z : Tm) (t : Nat) {b b₂ : Sub},
    (∀ A : Tm, (A.subst (Sub.upN t σ)).subst b = A.subst b₂) → z.IsSpine →
      ∀ A : Tm, (A.subst (Sub.upN (t + z.length) σ)).subst (z.spineSub b) =
        A.subst (z.spineSub b₂) := by
  intro z
  induction z with
  | nil => intro t b b₂ hb _; exact hb
  | cons x s _ ih =>
    intro t b b₂ hb sp A
    have next := ih (t + 1) (b := Sub.cons x b) (b₂ := Sub.cons x b₂) (subst_up_cons x hb) sp A
    have lenEq : (Tm.cons x s).length = s.length + 1 := rfl
    rw [lenEq, show t + (s.length + 1) = t + 1 + s.length by omega]
    exact next
  | _ => intro _ _ _ _ sp; exact sp.elim

/-- renaming a telescope and then substituting is substituting the telescope. -/
theorem pis_renameTele_subst {L : Nat} {β σ : Sub} {r : Ren}
    (agree : ∀ i, i < L → β (r i) = σ i) (B : Tm) :
    ∀ (ds : List (Bool × Tm)) (t : Nat), TeleScoped L t ds →
      (pis (renameTele r t ds) B).subst (Sub.upN t β) =
        pis (substTele σ t ds) (B.subst (Sub.upN (t + ds.length) β)) := by
  intro ds
  induction ds with
  | nil => intro t _; rfl
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro t h
    have next := ih (t + 1) h.2
    simp only [renameTele, substTele, pis, Tm.subst, List.length_cons]
    rw [subst_rename_upN h.1 agree, show t + (ds.length + 1) = t + 1 + ds.length by omega]
    exact congrArg (Tm.pi k _) next

/-- **the binder of a recursion hypothesis, instantiated at the declaration.** -/
theorem hypBinder_subst {L : Nat} {ds : List (Bool × Tm)} {β l : Sub} {motive x ix : Tm}
    {mot fields done pos : Nat} {flags : List Bool} {j' : Nat}
    (tele : TeleScoped L 0 ds) (spine : ix.IsSpine) (inside : ix.Scoped (L + ds.length))
    (hmot : motive.Scoped 0)
    (atMotive : β (done + fields + (mot - 1 - j')) = motive)
    (atField : β (done + (fields - 1 - pos)) = x)
    (agree : ∀ i, i < L → β (skip flags mot i + (fields - pos) + done) = l i) :
    (pis (renameTele (fun i => skip flags mot i + (fields - pos) + done) 0 ds)
      (.app true (LambdaP.Full.apps (.var (ds.length + done + fields + (mot - 1 - j'))) []
          (ix.rename (Ren.upN ds.length fun i => skip flags mot i + (fields - pos) + done)))
        (LambdaP.Full.apps (.var (ds.length + done + (fields - 1 - pos))) (ds.map Prod.fst)
          (varSpine ds.length 0)))).subst β =
      pis (substTele l 0 ds) (.app true
        (LambdaP.Full.apps motive [] (ix.subst (Sub.upN ds.length l)))
        (LambdaP.Full.apps (x.rename (· + ds.length)) (ds.map Prod.fst)
          (varSpine ds.length 0))) := by
  refine (pis_renameTele_subst agree _ ds 0 tele).trans ?_
  congr 1
  rw [Nat.zero_add]
  have motiveAt : (Tm.var (ds.length + done + fields + (mot - 1 - j'))).subst
      (Sub.upN ds.length β) = motive := by
    have key := weaken_subst (.var (done + fields + (mot - 1 - j'))) β ds.length
    simp only [Tm.rename, Tm.subst] at key
    rw [show ds.length + done + fields + (mot - 1 - j') =
      done + fields + (mot - 1 - j') + ds.length by omega]
    simp only [Tm.subst]
    rw [key, atMotive, closed_rename hmot]
  have fieldAt : (Tm.var (ds.length + done + (fields - 1 - pos))).subst
      (Sub.upN ds.length β) = x.rename (· + ds.length) := by
    have key := weaken_subst (.var (done + (fields - 1 - pos))) β ds.length
    simp only [Tm.rename, Tm.subst] at key
    rw [show ds.length + done + (fields - 1 - pos) =
      done + (fields - 1 - pos) + ds.length by omega]
    simp only [Tm.subst]
    rw [key, atField]
  simp only [Tm.subst]
  rw [apps_subst _ _ (spine.rename _), apps_subst _ _ (vars_spine _ _), motiveAt, fieldAt,
    varSpine_subst β ds.length ds.length (Nat.le_refl _), subst_rename_upN inside agree]

end LambdaP.Full
