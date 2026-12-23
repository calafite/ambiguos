/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealBlockBranch

/-!
# supplying the fixed arguments of a structural definition
-/

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime} {Γ : Ctx} {σ : Sub} {ρ : Layout}
  {env v : Val} {t T : Tm} {e : Expr} {fixed : List Val}

/-- reconstruct a sequence of applications from a run of the body. -/
theorem RunsTo.binders (h : RunsTo R (pushAll env fixed) e v) :
    Invoke R env (abstractions fixed.length e) fixed v := by
  induction fixed generalizing env with
  | nil => exact .done h
  | cons w ws ih => exact .more ⟨_, _, .lam⟩ (ih (env := .pair w env) h)

/-- replace a closed body by a call to its global name. -/
theorem Invoke.name {g} (h : Invoke R .nil e fixed v) (found : R.globals g = some e) :
    Invoke R env (.glob g) fixed v := by
  cases h with
  | done run =>
    obtain ⟨_, _, d⟩ := run
    exact .done ⟨_, _, .glob found d⟩
  | more run next =>
    obtain ⟨_, _, d⟩ := run
    exact .more ⟨_, _, .glob found d⟩ next

/-- the terminal body is checked with all the fixed variables in scope. -/
def AfterFixed (U S : Signature) (R : Runtime) (t : Tm) (e : Expr)
    (layout : Layout) (size : Nat) : Prop :=
  ∀ {Γ σ T} {fixed : List Val}, fixed.length = size →
    Judg U Γ (.typed t T) → SubTyped S σ Γ [] →
    Supplies S R Γ σ layout (pushAll .nil fixed) →
    Realises R (pushAll .nil fixed) e (Real S R (T.subst σ) (t.subst σ))

/-- each retained binder pushes the corresponding runtime value and each
dropped binder extends just the substitution. -/
theorem Judg.fixedBinders {ds : List (Bool × Tm)} (d : Judg U Γ (.typed (LambdaP.Full.lams ds t) T))
    (ext : Extends U S) (model : Interprets S S R) (sub : SubTyped S σ Γ [])
    (supply : Supplies S R Γ σ ρ (pushAll .nil fixed))
    (after : AfterFixed U S R t e (ds.foldl (fun layout d => layout.push d.1) ρ)
      (fixed.length + (ds.filter Prod.fst).length)) :
    Realises R (pushAll .nil fixed) (abstractions (ds.filter Prod.fst).length e)
      (Real S R (T.subst σ) ((LambdaP.Full.lams ds t).subst σ)) := by
  induction ds generalizing Γ T σ ρ fixed with
  | nil => exact after rfl d sub supply
  | cons p ds ih =>
    obtain ⟨k, A⟩ := p
    rw [LambdaP.Full.lams] at d ⊢
    obtain ⟨i, j, B, dom, cod, term, path⟩ := d.lambdaView ext sub
    have a := dom.extend ext
    have b := cod.extend ext
    have c := term.extend ext
    have fn := Interprets.term model ((Judg.lam (k := k) a b c).subst sub)
    intro steps u v ev
    apply path.real model
    cases k with
    | false =>
      apply Real.erased fn
      intro x arg
      have out := ih term (sub.cons arg.checked.left) (supply.drop x A) after steps u v ev
      exact out.beta model sub a b c arg.checked.left
    | true =>
      cases ev
      apply Real.closure fn
      intro x w arg input n i z run
      have next : Supplies S R (A :: Γ) (Sub.cons x σ) (ρ.push true)
          (pushAll .nil (fixed ++ [w])) := by
        rw [pushAll, List.foldl_append]
        exact supply.keep input
      have out := ih term (sub.cons arg.checked.left) next (by
        simp only [List.length_append, List.length_singleton]
        simp only [List.foldl_cons, List.filter_cons, ↓reduceIte, List.length_cons] at after
        rw [show fixed.length + 1 + (ds.filter Prod.fst).length =
          fixed.length + ((ds.filter Prod.fst).length + 1) by omega]
        exact after)
      rw [pushAll, List.foldl_append] at out
      exact (out n i z run).beta model sub a b c arg.checked.left

/-- recover the fixed spines, the indices and the result type of an elimination in the
prefix even if the body ends in conversion. -/
theorem Judg.elimView {F f j p ms hs ix s}
    (d : Judg U Γ (.typed (.elim f j p ms hs ix s) T))
    (found : U.families f = some F) (ext : Extends U S) (sub : SubTyped S σ Γ []) :
    ∃ l m M, F.members[j]? = some M ∧ ms.get j = some m ∧
      Judg U Γ (.fields p (bound F.params) blank) ∧
      Judg U Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) ∧
      Judg U Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) ∧
      Judg U Γ (.fields ix (bound M.indices) (p.spineSub blank)) ∧
      TypePath S ((Tm.app true (apps m [] ix) s).subst σ) (T.subst σ) := by
  generalize eq : Form.typed (.elim f j p ms hs ix s) T = J at d
  induction d generalizing T σ <;> cases eq
  case elim =>
    rename_i decl mem dp _ get dm _ dh _ di _ _ _
    rw [found] at decl
    cases decl
    exact ⟨_, _, _, mem, get, dp, dm, dh, di, .refl⟩
  case conv =>
    rename_i e _ _ ih
    obtain ⟨l, m, M, mem, get, dp, dm, dh, di, path⟩ := ih sub rfl
    exact ⟨l, m, M, mem, get, dp, dm, dh, di,
      path.trans (.step ((e.extend ext).subst sub) .refl)⟩

end LambdaP.Full
