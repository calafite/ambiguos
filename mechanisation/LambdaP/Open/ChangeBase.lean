/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.ChildTypes

/-!
# moving telescopes to related parameters
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {Γ Δ : Ctx} {σ τ b b' : Sub}
  {x y z t A : Tm} {ts : List Tm}

/-- a type family gives a common semantic test at related substitutions. -/
theorem Env.change {i} (env : Env S Γ σ τ) (ty : Linked S Γ (.sort i) A A)
    (h : El S (meaningOf S (A.subst σ)) (A.subst σ) x y) :
    El S (meaningOf S (A.subst τ)) (A.subst τ) x y := by
  have d := ty env.left env
  rw [d.meanings.2.chosen]
  exact h.convert d.checked.equal

/-- extend both contexts by the same witnessed local variable. -/
theorem Env.same {i} (env : Env S Γ σ τ) (form : Judg S Γ (.typed A (.sort i)))
    (ty : Linked S Γ (.sort i) A A)
    (h : El S (meaningOf S (A.subst σ)) (A.subst σ) x y) :
    Env S (A :: Γ) (Sub.cons x σ) (Sub.cons x τ) := by
  obtain ⟨l, r⟩ := (ty env.left env).meanings
  exact .cons env ⟨i, form⟩ l r (l.per.left h)

/-- change the base of a spine relation. only the left substitution
determines the entry types. -/
theorem SpineAt.change (h : SpineAt S (bound ts) σ x y z)
    (types : Telescope S Γ ts) (env : Env S Γ σ τ) :
    SpineAt S (bound ts) τ x y z := by
  induction ts generalizing Γ σ τ x y z with
  | nil => cases h; exact .nil
  | cons A ts ih =>
    cases h with
    | cons a c rest =>
      obtain ⟨i, ty, sem⟩ := types.head
      have eq := sem env.left env
      exact .cons (a.convert eq) (c.convert eq)
        (ih rest types.tail (env.same ty sem a.chosen))

/-- shift the anchor of each entry to the last endpoint. -/
theorem SpineAt.reverse (h : SpineAt S (bound ts) σ x y z)
    (types : Telescope S Γ ts) (env : Env S Γ σ σ) :
    SpineAt S (bound ts) σ z z x := by
  induction ts generalizing Γ σ x y z with
  | nil => cases h; exact .nil
  | cons A ts ih =>
    cases h with
    | cons a c rest =>
      obtain ⟨i, ty, sem⟩ := types.head
      have next := env.push ⟨i, ty⟩ (sem env env) c
      exact .cons c.right c.symm ((ih rest types.tail next.left).change types.tail next)

/-- relate the two endpoints with the first of them as the new anchor. -/
theorem SpineAt.endpoints (h : SpineAt S (bound ts) σ x y z)
    (types : Telescope S Γ ts) (env : Env S Γ σ σ) :
    SpineAt S (bound ts) σ y y z := by
  induction ts generalizing Γ σ x y z with
  | nil => cases h; exact .nil
  | cons A ts ih =>
    cases h with
    | cons a c rest =>
      obtain ⟨i, ty, sem⟩ := types.head
      have next := env.push ⟨i, ty⟩ (sem env env) a
      exact .cons a.right (a.symm.trans c) ((ih rest types.tail next.left).change types.tail next)

/-- each anchor relates to itself. -/
theorem SpineAt.self {es} (h : SpineAt S es σ x y z) : SpineAt S es σ x x x :=
  h.base.swap.base

/-- a telescope in the family model supplies the anchored spine judgement. -/
theorem Tele.spineAt {l r} (h : Tele S (meaningOf S) ts σ b x y l r)
    (types : Telescope S Γ ts) (env : Env S Γ σ σ) :
    SpineAt S (bound ts) σ x x y := by
  induction h generalizing Γ with
  | nil => exact .nil
  | @cons A _ _ _ a c _ _ _ _ head _ ih =>
    obtain ⟨i, ty, sem⟩ := types.head
    have e : Related S (A.subst _) a c := ⟨_, _, (sem env env).meanings.1, head⟩
    exact .cons e.left e (ih types.tail (env.same ty sem head))

/-- transport the left input of a telescope, retaining the tuple and
relating the resulting substitutions. -/
theorem Tele.change {l r} (h : Tele S (meaningOf S) ts σ b x y l r)
    (types : Telescope S Γ ts) (env : Env S Γ σ τ) (b' : Sub) :
    ∃ l' r', Tele S (meaningOf S) ts τ b' x y l' r' ∧ Env S (ts.reverse ++ Γ) l l' := by
  have w := (h.spineAt types env.left).change types env
  refine ⟨_, _, w.tele b', ?_⟩
  rw [h.extends_.1]
  exact (h.spineAt types env.left).self.env types env

/-- typed spine equality can be prefixed by an interpreted change of base,
and then read over an equal base. -/
theorem SpineAt.beforeAt {es} : ∀ {x y z σ τ Γ}, SpineAt S es σ x x y →
    Valid S Γ es → SubTyped S σ Γ S.ctx → SubEqual S σ τ Γ S.ctx →
    Judg S S.ctx (.fieldsEqual x z es σ) → Judg S S.ctx (.fieldsEqual y z es τ) := by
  induction es with
  | nil => intro _ _ _ _ _ _ h _ _ _ e; cases h; cases e; exact .nilEq
  | cons entry es ih =>
    intro x y z σ τ Γ h valid sub base eq
    cases h with
    | cons _ arg rest =>
      cases valid with
      | cons form tail =>
        cases eq with
        | consEq first last =>
          obtain ⟨_, d⟩ := form
          refine .consEq (.convEq (.trans (.symm arg.checked.equal) first)
            (d.functional sub base)) ?_
          cases entry with
          | mk k A bind =>
            cases bind
            · exact ih rest tail sub base last
            · exact ih rest tail (sub.cons arg.checked.left) (base.cons arg.checked.equal) last

/-- the same change with one base. -/
theorem SpineAt.before {es} (h : SpineAt S es σ x x y)
    (valid : Valid S Γ es) (sub : SubTyped S σ Γ S.ctx)
    (eq : Judg S S.ctx (.fieldsEqual x z es σ)) :
    Judg S S.ctx (.fieldsEqual y z es σ) := h.beforeAt valid sub sub.refl eq

end LambdaP.Full.Open
