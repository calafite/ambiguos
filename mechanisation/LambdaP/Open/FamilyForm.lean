/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.MoveRelation

/-!
# formation and congruence of family instances
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {F : Family} {f j : Nat} {M : Member}
  {Γ : Ctx} {p q ix iy : Tm} {σ ρ τ : Sub}

/-- the parameter base after closing a spine judgement. -/
theorem LinkedFields.atParams {es a b} (h : LinkedFields S Γ es (p.spineSub blank) a b)
    (shape : p.IsSpine) (l : Env S Γ ρ σ) (r : Env S Γ ρ τ) :
    SpineAt S es ((p.subst ρ).spineSub blank) (a.subst ρ) (a.subst σ) (b.subst τ) := by
  have out := h l r
  rw [spineSub_subst' ρ p shape] at out
  exact out

/-- equal parameters and indices give one semantic type. -/
theorem Presentation.same (d : Presentation S f F) (mem : F.members[j]? = some M)
    (pars : SpineAt S (bound F.params) blank p p q)
    (inds : SpineAt S (bound M.indices) (p.spineSub blank) ix ix iy) :
    dataSem S (meaningOf S) f F p j ix = dataSem S (meaningOf S) f F q j iy := by
  have types := d.telescope (covered_indices mem)
  have back := pars.reverse d.params .nil
  have e := d.environment pars
  have other := (inds.reverse types e.left).change types e
  have class_ : (fun r => Judg S S.ctx (.fieldsEqual p r (bound F.params) blank)) =
      fun r => Judg S S.ctx (.fieldsEqual q r (bound F.params) blank) :=
    funext fun _ => propext ⟨pars.before d.check.params .empty, back.before d.check.params .empty⟩
  have positions : (fun r => ∀ N, F.members[j]? = some N →
        Judg S S.ctx (.fieldsEqual ix r (bound N.indices) (p.spineSub blank))) =
      fun r => ∀ N, F.members[j]? = some N →
        Judg S S.ctx (.fieldsEqual iy r (bound N.indices) (q.spineSub blank)) := by
    funext r
    refine propext ⟨fun h N m => ?_, fun h N m => ?_⟩ <;>
      (have same := m; rw [mem] at same; cases same)
    · exact inds.beforeAt (d.check.indices (List.mem_of_getElem? mem)) e.typed e.equal (h _ m)
    · exact other.beforeAt (d.check.indices (List.mem_of_getElem? mem)) e.symm.typed
        e.symm.equal (h _ m)
  simp only [dataSem, class_, positions, Sem.mk.injEq, and_true]
  funext a b
  exact propext ⟨fun h => DataRel.move h d pars mem inds,
    fun h => DataRel.move h d back mem other⟩

/-- related closed instances of a family member. -/
theorem Presentation.related (d : Presentation S f F) (mem : F.members[j]? = some M)
    (pars : SpineAt S (bound F.params) blank p p q)
    (inds : SpineAt S (bound M.indices) (p.spineSub blank) ix ix iy) :
    Related S (.sort F.level) (.data f j p ix) (.data f j q iy) := by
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
theorem Presentation.form (d : Presentation S f F) (sig : Ground S)
    (mem : F.members[j]? = some M)
    (eq : Judg S Γ (.equal (.data f j p ix) (.data f j q iy) (.sort F.level)))
    (params : LinkedFields S Γ (bound F.params) blank p q)
    (indices : LinkedFields S Γ (bound M.indices) (p.spineSub blank) ix iy) :
    Linked S Γ (.sort F.level) (.data f j p ix) (.data f j q iy) := by
  intro ρ σ τ l r
  have ps := (eq.ends sig.tables l.formed).1.dataShape.1
  have pars := params l r
  have inds := indices.atParams ps l r
  have old := d.environment pars.swap.base
  have ts := d.telescope (covered_indices mem)
  exact d.related mem (pars.endpoints d.params .nil) ((inds.endpoints ts old.left).change ts old)

end LambdaP.Full.Open
