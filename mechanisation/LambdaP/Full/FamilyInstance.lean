/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Fundamental

/-!
# interpretation of the types and indices in a family declaration
-/

namespace LambdaP.Full

/-- a checked declaration with its judgements interpreted in the current model. -/
structure Presentation (S : Signature) (R : Runtime) (f : Nat) (F : Family) where
  level : Ctx → Tm → Nat
  found : S.families f = some F
  check : F.Checked S
  params : Telescope S R [] F.params
  small : ∀ Δ t, Declared F Δ t → level Δ t ≤ F.level
  types : ∀ Δ t, Declared F Δ t →
    Judg S (Δ.reverse ++ F.params.reverse) (.typed t (.sort (level Δ t))) ∧
    Linked S R (Δ.reverse ++ F.params.reverse) (.sort (level Δ t)) t t
  uses : ∀ Δ N ix, IndexUse F Δ N ix →
    LinkedFields S R (Δ.reverse ++ F.params.reverse) (bound N.indices) (F.base Δ) ix ix

/-- a closed instance of the parameters. -/
abbrev Parameters (S : Signature) (R : Runtime) (F : Family) (p : Tm) : Prop :=
  SpineAt S R (bound F.params) blank p p p

/-- the parameter variables above the last local entries still read the
original parameter spine. -/
def Above (F : Family) (p : Tm) (Δ : Ctx) (σ : Sub) : Prop :=
  (varSpine F.params.length Δ.length).subst σ = p

variable {S U : Signature} {R : Runtime} {F : Family} {f : Nat} {p p' : Tm}
  {Δ Γ : Ctx} {σ τ : Sub} {x y t : Tm}

/-- the earlier prefix interprets every judgement of the declaration. -/
theorem Family.Checked.presentation (h : F.Checked U) (ext : Extends U S)
    (ih : Interprets U S R) (found : S.families f = some F) :
    Nonempty (Presentation S R f F) := by
  have chk := h.extend ext
  cases h with
  | @intro level _ pars small types uses =>
    refine ⟨⟨fun Δ t => level (Δ.reverse ++ F.params.reverse) t, found, chk, ?_, small,
      fun Δ t e => ⟨(types _ _ e).extend ext, ih (types _ _ e)⟩, ?_⟩⟩
    · intro before A after e
      rw [List.append_nil]
      exact ⟨_, (pars _ _ _ e).extend ext, ih (pars _ _ _ e)⟩
    · intro Δ M ix use
      exact ih (uses _ _ _ use)

/-- every covered local telescope is interpreted over the parameters. -/
theorem Presentation.telescope (d : Presentation S R f F) (h : Covered F Δ) :
    Telescope S R F.params.reverse Δ :=
  fun before t after e => ⟨_, d.types _ _ (h before t after e)⟩

/-- a parameter spine supplies the initial environment of the declaration. -/
theorem Presentation.environment (d : Presentation S R f F)
    (e : SpineAt S R (bound F.params) blank p p p') :
    Env S R F.params.reverse (p.spineSub blank) (p'.spineSub blank) := by
  simpa using e.env d.params (Env.nil (τ := blank))

/-- the original parameters are read at offset zero. -/
theorem Parameters.above (h : Parameters S R F p) :
    Above F p [] (p.spineSub blank) := by
  unfold Above
  rw [← h.first.1.bound_length]
  exact Tm.spine_vars h.first.1.isSpine blank

/-- the family base is the parameter substitution after closing its context. -/
theorem Above.base (h : Above F p Δ σ) :
    (fun i => (F.base Δ i).subst σ) = p.spineSub blank := by
  unfold Family.base
  rw [spineSub_subst' _ _ (vars_spine _ _), show _ = p from h]
  rfl

/-- one more local entry shifts the parameters by one. -/
theorem Above.cons (h : Above F p Δ σ) (a A : Tm) :
    Above F p (Δ ++ [A]) (Sub.cons a σ) := by
  unfold Above at *
  rw [List.length_append, List.length_singleton, ← h]
  generalize F.params.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [varSpine, varSpine, Tm.subst, Tm.subst, Tm.subst, Tm.subst, ih,
      show Δ.length + 1 + n = Δ.length + n + 1 by omega]
    rfl

/-- closing a telescope preserves the parameter variables above it. -/
theorem Above.tele {Φ l r s s'} (h : Above F p Δ σ)
    (w : Tele S Φ Γ σ τ s s' l r) : Above F p (Δ ++ Γ) l := by
  induction w generalizing Δ with
  | nil => rwa [List.append_nil]
  | @cons A _ _ _ a _ _ _ _ _ _ _ ih =>
    simpa using ih (h.cons a A)

/-- the second substitution also preserves its parameter variables. -/
theorem Above.teleRight {Φ l r s s'} (h : Above F p Δ τ)
    (w : Tele S Φ Γ σ τ s s' l r) : Above F p (Δ ++ Γ) r := by
  induction w generalizing Δ with
  | nil => rwa [List.append_nil]
  | @cons A _ _ _ _ a _ _ _ _ _ _ ih =>
    simpa using ih (h.cons a A)

/-- the chosen meaning agrees on the two instances of each reached type. -/
theorem Presentation.instances (d : Presentation S R f F) (params : Parameters S R F p)
    {s s'} (decl : Declared F Δ t)
    (w : Tele S (meaningOf S R) Δ (p.spineSub blank) (p.spineSub blank) s s' σ τ) :
    Related S R (.sort (d.level Δ t)) (t.subst σ) (t.subst τ) := by
  have env := w.env (d.telescope decl.covered) (d.environment params)
  exact (d.types _ _ decl).2 env.left env

/-- the model laws for the telescopes of a closed family instance. -/
theorem Presentation.coherent (d : Presentation S R f F) (params : Parameters S R F p) :
    Coherent S (meaningOf S R) F (p.spineSub blank) where
  per := fun _ _ _ _ _ _ decl w => (d.instances params decl w).meanings.1.per
  equal := fun _ _ _ _ _ _ decl w => ⟨_, (d.instances params decl w).checked.equal⟩
  swap := fun _ _ _ _ _ _ _ _ _ decl w _ => (d.instances params decl w).meanings.2.chosen

/-- declared indices respect the two closing substitutions. -/
theorem Presentation.indices {M ix} (d : Presentation S R f F) (use : IndexUse F Δ M ix)
    (h : Env S R (Δ.reverse ++ F.params.reverse) σ τ) (base : Above F p Δ σ) :
    SpineAt S R (bound M.indices) (p.spineSub blank)
      (ix.subst σ) (ix.subst σ) (ix.subst τ) := by
  have e := d.uses _ _ _ use h.left h
  rwa [base.base] at e

end LambdaP.Full
