/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Products

/-!
# abstraction and local definitions
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {Γ : Ctx} {A A' B a a' b b' f g : Tm}
  {k : Bool} {i j : Nat} {ρ σ : Sub}

/-- introduce the product test one application at a time. -/
theorem Related.function (pair : CheckedPair S (.pi k A B) f g)
    (ty : Related S (.sort i) (.pi k A B) (.pi k A B))
    (test : ∀ x y, Related S A x y →
      Related S (B.inst x) (.app k f x) (.app k g y)) :
    Related S (.pi k A B) f g := by
  obtain ⟨_, m, _⟩ := ty.decode
  apply pair.related m
  cases m with
  | pi r dom fam =>
      cases r.fixed trivial
      exact fun x y e => (test x y ⟨_, _, dom, e⟩).atMeaning (fam x y e)
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial
  | neutral _ b => exact (b.no_value (.refl _) trivial).elim

/-- beta at a substituted abstraction, with the result type read at the base. -/
theorem Env.beta (h : Env S Γ ρ σ) (dA : Judg S Γ (.typed A (.sort i)))
    (dB : Judg S (A :: Γ) (.typed B (.sort j))) (db : Judg S (A :: Γ) (.typed b B))
    (da : Typed S a (A.subst ρ)) :
    Equal S (.app k (.lam k (A.subst σ) (b.subst σ.up)) a) (b.subst (Sub.cons a σ))
      ((B.subst ρ.up).inst a) := by
  have arg : Typed S a (A.subst σ) := .conv da (dA.functional h.typed h.equal)
  have beta := Judg.beta (k := k) (A := A.subst σ) (B := B.subst σ.up)
    (b := b.subst σ.up) (i := i) (j := j)
    (dA.subst h.symm.typed) (dB.subst (h.symm.typed.up _)) (db.subst (h.symm.typed.up _)) arg
  rw [Tm.subst_up_inst, Tm.subst_up_inst] at beta
  rw [Tm.subst_up_inst]
  exact .convEq beta (.symm (dB.functional (h.typed.cons da) (h.equal.cons (.reflexive da))))

/-- related bodies give related abstractions even with a changed annotation. -/
theorem Linked.lam (sig : CheckedTables S) (dA : Judg S Γ (.typed A (.sort i)))
    (dB : Judg S (A :: Γ) (.typed B (.sort j))) (db : Judg S (A :: Γ) (.typed b B))
    (eq : Judg S Γ (.equal (.lam k A b) (.lam k A' b') (.pi k A B)))
    (dom : Linked S Γ (.sort i) A A) (cod : Linked S (A :: Γ) (.sort j) B B)
    (body : Linked S (A :: Γ) B b b') :
    Linked S Γ (.pi k A B) (.lam k A b) (.lam k A' b') := by
  intro ρ σ τ l r
  have pair := eq.closings sig l r
  have piTy := Linked.pi (k := k) sig ⟨i, dA⟩ (.reflexive (.pi dA dB)) dom cod l.left l.left
  refine Related.function pair piTy ?_
  intro x y arg
  have result := body (l.push ⟨i, dA⟩ (dom l.left l) arg.left)
    (r.push ⟨i, dA⟩ (dom l.left r) arg)
  rw [← Tm.subst_up_inst] at result
  refine result.contracts (.ofEq sig (.appCong pair.equal arg.checked.equal))
    (l.beta dA dB db arg.checked.left) ?_ ?_
  · rw [← Tm.subst_up_inst]
    exact .step .beta (.refl _)
  · rw [← Tm.subst_up_inst]
    exact .step .beta (.refl _)

/-- semantic substitution under one binder. -/
theorem Linked.inst (ty : IsType S Γ A) (dom : Linked S Γ (.sort i) A A)
    (arg : Linked S Γ A a a') (body : Linked S (A :: Γ) B b b') :
    Linked S Γ (B.inst a) (b.inst a) (b'.inst a') := by
  intro ρ σ τ l r
  simp only [Tm.subst_inst, Tm.subst_up_inst]
  exact body (l.push ty (dom l.left l) (arg.left l.left l))
    (r.push ty (dom l.left r) (arg l.left r))

/-- both applications contract to the substituted body with the same mark. -/
theorem Linked.beta (sig : CheckedTables S) (dA : Judg S Γ (.typed A (.sort i)))
    (dB : Judg S (A :: Γ) (.typed B (.sort j))) (db : Judg S (A :: Γ) (.typed b B))
    (da : Judg S Γ (.typed a A)) (dom : Linked S Γ (.sort i) A A)
    (arg : Linked S Γ A a a) (body : Linked S (A :: Γ) B b b) :
    Linked S Γ (B.inst a) (.app k (.lam k A b) a) (b.inst a) := by
  apply Linked.compute sig (.beta dA dB db da) (Linked.inst ⟨i, dA⟩ dom arg body)
  intro σ
  rw [Tm.subst_inst]
  exact .beta

/-- interpretation of the local definition equation. -/
theorem Linked.zeta (sig : CheckedTables S) (dA : Judg S Γ (.typed A (.sort i)))
    (da : Judg S Γ (.typed a A)) (db : Judg S (A :: Γ) (.typed b B))
    (dom : Linked S Γ (.sort i) A A) (arg : Linked S Γ A a a)
    (body : Linked S (A :: Γ) B b b) :
    Linked S Γ (B.inst a) (.letE k A a b) (b.inst a) := by
  apply Linked.compute sig (.zeta dA da db) (Linked.inst ⟨i, dA⟩ dom arg body)
  intro σ
  rw [Tm.subst_inst]
  exact .zeta

/-- congruence of local definitions uses the same extension as substitution. -/
theorem Linked.letE (sig : CheckedTables S) (dA : Judg S Γ (.typed A (.sort i)))
    (da : Judg S Γ (.typed a A)) (db : Judg S (A :: Γ) (.typed b B))
    (eq : Judg S Γ (.equal (.letE k A a b) (.letE k A' a' b') (B.inst a)))
    (dom : Linked S Γ (.sort i) A A) (arg : Linked S Γ A a a')
    (body : Linked S (A :: Γ) B b b') :
    Linked S Γ (B.inst a) (.letE k A a b) (.letE k A' a' b') := by
  intro ρ σ τ l r
  have h := Linked.inst ⟨i, dA⟩ dom arg body l r
  refine h.contracts (eq.closings sig l r)
    ((Judg.zeta dA da db).closings sig l l).equal ?_ ?_
  · rw [Tm.subst_inst]; exact .step .zeta (.refl _)
  · rw [Tm.subst_inst]; exact .step .zeta (.refl _)

end LambdaP.Full.Open
