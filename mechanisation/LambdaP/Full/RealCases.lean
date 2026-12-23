/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealProducts

/-!
# identity elimination and literal dispatch
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {A x P d y q bs s : Tm}
  {ρ : Layout} {i j : Nat} {v : Val}

/-- the runtime need not distinguish identity proofs. -/
theorem Real.identity (h : Related S R (.id A x y) q q) : Real S R (.id A x y) q v := by
  obtain ⟨_, _, m, _⟩ := h
  unfold Real
  rw [m.chosen]
  cases m with
  | id => trivial
  | sort r | void r | litTy r | pi r | data r => cases r.fixed trivial

/-- the erased identity eliminator runs just the base case. -/
theorem RealTerm.jElim (sig : Ordered S) (model : Interprets S S R)
    (ty : Judg S Γ (.typed A (.sort i))) (proof : Judg S Γ (.typed q (.id A x y)))
    (m : Judg S Γ (.typed P (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))))
    (base : Judg S Γ (.typed d (.app true (.app true P x) (.refl A x))))
    (ih : RealTerm U S R Γ d (.app true (.app true P x) (.refl A x))) :
    RealTerm U S R Γ (.jElim A x P d y q) (.app true (.app true P y) q) := by
  intro σ ρ env e sub supply er _ _ _ run
  rw [eraseWith] at er
  obtain ⟨_, code, rfl⟩ := unaryCode er
  cases run with
  | jay ev =>
    have motive := model.term (m.subst sub)
    simp only [Tm.subst, Tm.shift_subst_up] at motive
    obtain ⟨a, p, _⟩ := (model.term (proof.subst sub)).proof sig
    have eq := Related.jEquation (i := i) sig (ty.subst sub) motive a p (base.subst sub)
    have r := (ih sub supply code _ _ _ ev).cast (motive.motiveJ a p).symm
    exact r.equal model (.symm eq)

/-- selecting an erased literal branch gives the code of the same source branch. -/
theorem select_erased {fallback table}
    (code : eraseWith U totalName ρ (.branches fallback) bs = some table)
    (defaultCode : eraseWith U totalName ρ .term d = some fallback)
    (labels : bs.IsBranches) (n : Nat) :
    table.select n = eraseWith U totalName ρ .term (bs.atLiteral d n) := by
  induction bs generalizing table with
  | nil =>
    cases code
    exact defaultCode.symm
  | branch v t rest _ ih =>
    rw [eraseWith] at code
    obtain ⟨_, _, left, right, rfl⟩ := binaryCode code
    unfold Tm.atLiteral
    simp only [Expr.select, Tm.find]
    by_cases same : v = n
    · subst v; simpa using left.symm
    · simpa [same, Ne.symm same, Tm.atLiteral] using ih right labels.2
  | _ => cases labels

/-- the literal seen at runtime determines a typed equation at the closed scrutinee. -/
theorem Judg.literalInstance {σ n} (sig : Ordered S) (sub : SubTyped S σ Γ [])
    (labels : bs.IsBranches) (m : Judg S Γ (.typed P (.pi true .litTy (.sort i))))
    (branches : ∀ v body, bs.find v = some body → Judg S Γ (.typed body (.app true P (.lit v))))
    (fallback : ∀ v, bs.find v = none → Judg S Γ (.typed d (.app true P (.lit v))))
    (scr : Equal S (s.subst σ) (.lit n) .litTy) :
    Equal S ((Tm.litCase P bs d s).subst σ) ((bs.atLiteral d n).subst σ)
      ((Tm.app true P s).subst σ) := by
  rw [← Tm.atLiteral_subst labels]
  refine Judg.literalEq (i := i) sig (labels.subst _) (m.subst sub) ?_ ?_ scr
  · intro v body e
    rw [find_subst _ _ labels, Option.map_eq_some_iff] at e
    obtain ⟨b, found, rfl⟩ := e
    exact (branches v b found).subst sub
  · intro v e
    rw [find_subst _ _ labels, Option.map_eq_none_iff] at e
    exact (fallback v e).subst sub

/-- inversion of a successful step of an optional translation. -/
theorem bindCode {α β : Type} {a : Option α} {f : α → Option β} {b}
    (h : (a >>= f) = some b) : ∃ x, a = some x ∧ f x = some b := by
  cases a with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- the literal case uses the same label for the kernel equation and the runtime test. -/
theorem RealTerm.litCase (sig : Ordered S) (model : Interprets S S R)
    (labels : bs.IsBranches) (m : Judg S Γ (.typed P (.pi true .litTy (.sort i))))
    (branches : ∀ v body, bs.find v = some body → Judg S Γ (.typed body (.app true P (.lit v))))
    (fallback : ∀ v, bs.find v = none → Judg S Γ (.typed d (.app true P (.lit v))))
    (b : ∀ v body, bs.find v = some body → RealTerm U S R Γ body (.app true P (.lit v)))
    (df : ∀ v, bs.find v = none → RealTerm U S R Γ d (.app true P (.lit v)))
    (ih : RealTerm U S R Γ s .litTy) :
    RealTerm U S R Γ (.litCase P bs d s) (.app true P s) := by
  intro σ ρ env e sub supply er _ _ _ run
  rw [eraseWith] at er
  obtain ⟨_, de, rest⟩ := bindCode er
  obtain ⟨_, se, rest⟩ := bindCode rest
  obtain ⟨_, te, eq⟩ := bindCode rest
  cases eq
  cases run with
  | caseCon scr _ _ =>
    obtain ⟨_, bad, _⟩ := (ih sub supply se _ _ _ scr).literal
    cases bad
  | @caseLit _ _ _ n _ _ _ _ _ _ scr get ev =>
    obtain ⟨_, same, red⟩ := (ih sub supply se _ _ _ scr).literal
    cases same
    rw [select_erased te de labels] at get
    have branch : RealTerm U S R Γ (bs.atLiteral d n) (.app true P (.lit n)) := by
      unfold Tm.atLiteral
      cases h : bs.find n with
      | none => exact fun {_ _ _ _} => df n h
      | some body => exact fun {_ _ _ _} => b n body h
    have eq := Judg.literalInstance (s := s) sig sub labels m branches fallback red.2.2
    have move := Judg.appCong (B := .sort i) (A := .litTy) (k := true)
      (f := P.subst σ) (.reflexive (m.subst sub)) red.2.2
    exact ((branch sub supply get _ _ _ ev).convert model (.symm move)).equal model (.symm eq)

end LambdaP.Full
