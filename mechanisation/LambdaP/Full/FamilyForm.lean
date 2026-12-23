/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.MoveReal

/-!
# formation and congruence of family instances
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j : Nat} {M : Member}
  {Γ : Ctx} {p q ix iy : Tm} {σ ρ τ : Sub}

/-- spine shape of the parameters of any typed member, through conversion. -/
theorem Judg.dataShape {A} (h : Judg S Γ (.typed (.data f j p ix) A)) :
    p.IsSpine ∧ ix.IsSpine := by
  generalize shape : Form.typed (.data f j p ix) A = J at h
  induction h generalizing A <;> cases shape
  case data params _ indices _ => exact ⟨params.isSpine, indices.isSpine⟩
  case conv => solve_by_elim

/-- the parameter base after closing a spine judgement. -/
theorem LinkedFields.atParams {es a b} (h : LinkedFields S R Γ es (p.spineSub blank) a b)
    (shape : p.IsSpine) (l : Env S R Γ ρ σ) (r : Env S R Γ ρ τ) :
    SpineAt S R es ((p.subst ρ).spineSub blank) (a.subst ρ) (a.subst σ) (b.subst τ) := by
  have out := h l r
  rw [spineSub_subst' ρ p shape] at out
  exact out

/-- parameter conversion preserves the nesting of declared types. -/
theorem Presentation.nest (d : Presentation S R f F)
    (pars : SpineAt S R (bound F.params) blank p p q) :
    familyNest S (meaningOf S R) F p = familyNest S (meaningOf S R) F q := by
  unfold familyNest
  congr 1
  funext Δ t a
  by_cases decl : Declared F Δ t
  · have e := d.environment pars
    have types := d.telescope decl.covered
    have same : Spines S (meaningOf S R) Δ (p.spineSub blank) a a ↔
        Spines S (meaningOf S R) Δ (q.spineSub blank) a a := by
      constructor
      · rintro ⟨_, _, w⟩
        exact ⟨_, _, ((w.spineAt types e.left).change types e).tele _⟩
      · rintro ⟨_, _, w⟩
        exact ⟨_, _, ((w.spineAt types e.symm.left).change types e.symm).tele _⟩
    by_cases w : Spines S (meaningOf S R) Δ (p.spineSub blank) a a
    · simp only [decl, w, same.mp w, and_self, ↓reduceIte]
      obtain ⟨_, _, tele⟩ := w
      have env := (tele.spineAt types e.left).env types e
      rw [((d.types _ _ decl).2 env.left env).meanings.2.chosen]
    · simp [decl, w, mt same.mpr w]
  · simp [decl]

/-- equal parameters and indices give one relation and one runtime predicate. -/
theorem Presentation.same (d : Presentation S R f F) (mem : F.members[j]? = some M)
    (pars : SpineAt S R (bound F.params) blank p p q)
    (inds : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy) :
    dataSem S R (meaningOf S R) f F p j ix = dataSem S R (meaningOf S R) f F q j iy := by
  have types := d.telescope (covered_indices mem)
  have back := pars.reverse d.params .nil
  have e := d.environment pars
  have other := (inds.reverse types e.left).change types e
  have eq := d.dataEqual mem pars inds
  simp only [dataSem, d.nest pars, Sem.mk.injEq, and_true]
  constructor
  · funext a b
    exact propext ⟨fun h => DataRel.move h d pars mem inds,
      fun h => DataRel.move h d back mem other⟩
  · funext a v
    exact propext ⟨fun h => DataReal.move h d pars iy eq,
      fun h => DataReal.move h d back ix (.symm eq)⟩

/-- related closed instances of a family member. -/
theorem Presentation.related (d : Presentation S R f F) (mem : F.members[j]? = some M)
    (pars : SpineAt S R (bound F.params) blank p p q)
    (inds : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy) :
    Related S R (.sort F.level) (.data f j p ix) (.data f j q iy) := by
  have back := pars.reverse d.params .nil
  have e := d.environment pars
  have types := d.telescope (covered_indices mem)
  have other := (inds.reverse types e.left).change types e
  have l := d.meaning mem pars.self inds.self
  have r := d.meaning mem back.self other.self
  rw [← d.same mem pars inds] at r
  exact CheckedPair.types
    ⟨d.check.form d.found mem pars.first.1 inds.first.1,
     d.check.form d.found mem back.first.1 other.first.1, d.dataEqual mem pars inds⟩ l r

/-- the formation and congruence operation of an interpreted declaration. -/
theorem Presentation.form (d : Presentation S R f F) (sig : Ordered S)
    (mem : F.members[j]? = some M)
    (eq : Judg S Γ (.equal (.data f j p ix) (.data f j q iy) (.sort F.level)))
    (params : LinkedFields S R Γ (bound F.params) blank p q)
    (indices : LinkedFields S R Γ (bound M.indices) (p.spineSub blank) ix iy) :
    Linked S R Γ (.sort F.level) (.data f j p ix) (.data f j q iy) := by
  intro ρ σ τ l r
  have ps := (eq.endpoints sig l.formed).1.dataShape.1
  have pars := params l r
  have inds := indices.atParams ps l r
  have old := d.environment pars.swap.base
  have ts := d.telescope (covered_indices mem)
  exact d.related mem (pars.endpoints d.params .nil) ((inds.endpoints ts old.left).change ts old)

end LambdaP.Full
