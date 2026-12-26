/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealLayout

/-!
# closures and erased products
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {A B a b f : Tm}
  {v w env : Val} {body : Expr} {k : Bool} {i j : Nat}

/-- a successful unary translation has a translated argument. -/
theorem unaryCode {op : Expr → Expr} {a : Option Expr} {e} (h : op <$> a = some e) :
    ∃ x, a = some x ∧ op x = e := by
  cases a <;> simp_all

/-- a successful binary translation has both arguments. -/
theorem binaryCode {op : Expr → Expr → Expr} {a b : Option Expr} {e}
    (h : op <$> a <*> b = some e) : ∃ x y, a = some x ∧ b = some y ∧ op x y = e := by
  cases a <;> cases b <;> cases h <;> simp

/-- use the closure test at a retained argument. -/
theorem Real.apply (fn : Real S R (.pi true A B) f (.clos env body))
    (ft : Related S R (.pi true A B) f f) (arg : Related S R A a a) (input : Real S R A a w) :
    Realises R (.pair w env) body (Real S R (B.inst a) (.app true f a)) := by
  obtain ⟨_, _, m, _⟩ := ft
  unfold Real at fn input ⊢
  rw [m.chosen] at fn
  cases m with
  | pi r dom left =>
    cases r.fixed trivial
    have e := arg.atMeaning dom
    obtain ⟨_, _, same, run⟩ := fn
    cases same
    rw [dom.chosen] at input
    rw [(left _ _ e).chosen]
    exact run a w e input
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

/-- apply an erased product at any witnessed argument without a runtime value. -/
theorem Real.skip (fn : Real S R (.pi false A B) f v)
    (ft : Related S R (.pi false A B) f f) (arg : Related S R A a a) :
    Real S R (B.inst a) (.app false f a) v := by
  obtain ⟨_, _, m, _⟩ := ft
  unfold Real at fn ⊢
  rw [m.chosen] at fn
  cases m with
  | pi r dom left =>
    cases r.fixed trivial
    have e := arg.atMeaning dom
    rw [(left _ _ e).chosen]
    exact fn a e
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

/-- establish the closure test at a retained product. -/
theorem Real.closure (ft : Related S R (.pi true A B) f f)
    (test : ∀ a w, Related S R A a a → Real S R A a w →
      Realises R (.pair w env) body (Real S R (B.inst a) (.app true f a))) :
    Real S R (.pi true A B) f (.clos env body) := by
  obtain ⟨_, _, m, _⟩ := ft
  unfold Real
  rw [m.chosen]
  cases m with
  | pi r dom left =>
    cases r.fixed trivial
    refine ⟨env, body, rfl, ?_⟩
    intro a w e input
    have run := test a w ⟨_, _, dom, e⟩ (by unfold Real; rw [dom.chosen]; exact input)
    unfold Real at run
    rwa [(left _ _ e).chosen] at run
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

/-- establish the test for a dropped product. -/
theorem Real.erased (ft : Related S R (.pi false A B) f f)
    (test : ∀ a, Related S R A a a → Real S R (B.inst a) (.app false f a) v) :
    Real S R (.pi false A B) f v := by
  obtain ⟨_, _, m, _⟩ := ft
  unfold Real
  rw [m.chosen]
  cases m with
  | pi r dom left =>
    cases r.fixed trivial
    intro a e
    have h := test a ⟨_, _, dom, e⟩
    unfold Real at h
    rwa [(left _ _ e).chosen] at h
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

/-- a body realiser under a fresh argument validates beta at the same mark. -/
theorem Real.beta {σ} (h : Real S R (B.subst (Sub.cons a σ)) (b.subst (Sub.cons a σ)) v)
    (model : Interprets S S R) (sub : SubTyped S σ Γ [])
    (ty : Judg S Γ (.typed A (.sort i))) (cod : Judg S (A :: Γ) (.typed B (.sort j)))
    (term : Judg S (A :: Γ) (.typed b B)) (arg : Typed S a (A.subst σ)) :
    Real S R ((B.subst σ.up).inst a) (.app k (.lam k (A.subst σ) (b.subst σ.up)) a) v := by
  rw [← Tm.subst_up_inst, ← Tm.subst_up_inst] at h
  exact h.equal model (.symm (.beta (i := i) (j := j) (ty.subst sub)
    (cod.subst (sub.up _)) (term.subst (sub.up _)) arg))

/-- abstraction extends the kernel substitution at both marks. -/
theorem RealTerm.lam (model : Interprets S S R)
    (ty : Judg S Γ (.typed A (.sort i))) (cod : Judg S (A :: Γ) (.typed B (.sort j)))
    (term : Judg S (A :: Γ) (.typed b B)) (ih : RealTerm U S R (A :: Γ) b B) :
    RealTerm U S R Γ (.lam k A b) (.pi k A B) := by
  intro σ ρ env e sub supply er n u v run
  have ft := model.term ((Judg.lam (k := k) ty cod term).subst sub)
  cases k with
  | true =>
    simp only [eraseWith] at er
    obtain ⟨body, code, rfl⟩ := unaryCode er
    cases run
    apply Real.closure ft
    intro x w arg input s j v ev
    have h := ih (sub.cons arg.checked.left) (supply.keep input) code s j v ev
    exact h.beta model sub ty cod term arg.checked.left
  | false =>
    apply Real.erased ft
    intro x arg
    have h := ih (sub.cons arg.checked.left) (supply.drop x A) er n u v run
    exact h.beta model sub ty cod term arg.checked.left

/-- applications evaluate an argument precisely at a retained mark. -/
theorem RealTerm.app (model : Interprets S S R)
    (fn : Judg S Γ (.typed f (.pi k A B))) (arg : Judg S Γ (.typed a A))
    (ih : RealTerm U S R Γ f (.pi k A B)) (ia : RealTerm U S R Γ a A) :
    RealTerm U S R Γ (.app k f a) (B.inst a) := by
  intro σ ρ env e sub supply er n u v run
  have ft := model.term (fn.subst sub)
  have atA := model.term (arg.subst sub)
  rw [Tm.subst_inst]
  cases k with
  | true =>
    rw [eraseWith] at er
    obtain ⟨_, _, ef, ea, rfl⟩ := binaryCode er
    cases run with
    | app fn arg body =>
      exact (ih sub supply ef _ _ _ fn).apply ft atA (ia sub supply ea _ _ _ arg) _ _ _ body
  | false =>
    exact (ih sub supply er _ _ _ run).skip ft atA

/-- a local definition extends the layout and transports its result by zeta. -/
theorem RealTerm.letE (model : Interprets S S R)
    (ty : Judg S Γ (.typed A (.sort i))) (arg : Judg S Γ (.typed a A))
    (term : Judg S (A :: Γ) (.typed b B)) (ia : RealTerm U S R Γ a A)
    (ih : RealTerm U S R (A :: Γ) b B) :
    RealTerm U S R Γ (.letE k A a b) (B.inst a) := by
  intro σ ρ env e sub supply er n u v run
  have eq := (Judg.zeta (k := k) ty arg term).subst sub
  simp only [Form.subst, Tm.subst_inst, Tm.subst_up_inst] at eq
  rw [Tm.subst_inst, Tm.subst_up_inst]
  refine Real.equal ?_ model (.symm eq)
  have next := sub.cons (A := A) (a := a.subst σ) (arg.subst sub)
  cases k with
  | true =>
    rw [eraseWith] at er
    obtain ⟨_, _, ea, eb, rfl⟩ := binaryCode er
    cases run with
    | letE input body =>
      exact ih next (supply.keep (ia sub supply ea _ _ _ input)) eb _ _ _ body
  | false =>
    exact ih next (supply.drop _ _) er _ _ _ run

end LambdaP.Full
