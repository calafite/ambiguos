/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.MoveRelation

/-!
# changing the parameters of a family realiser
-/

namespace LambdaP.Full

/-- in the function case the final index condition is needed after
all the arguments have been supplied. -/
def RealMode.Move (S : Signature) (R : Runtime) (f : Nat) (F : Family)
    (p q : Tm) : RealMode → Prop
  | .value j ix a v => ∀ iy, Equal S (.data f j p ix) (.data f j q iy) (.sort F.level) →
      DataReal S R (meaningOf S R) f F q (.value j iy a v)
  | .fields args l a v => ∀ before l', Inside F before args →
      Locals S R F p q (before.filterMap Arg.ordinary?) l l' →
      DataReal S R (meaningOf S R) f F q (.fields args l' a v)
  | .function ds l j ix x v => ∀ Δ l', Locals S R F p q Δ l l' →
      CoveredAfter F Δ (ds.map Prod.snd) →
      (∀ σ τ, Locals S R F p q (Δ ++ ds.map Prod.snd) σ τ →
        Equal S (.data f j p (ix.subst σ)) (.data f j q (ix.subst τ)) (.sort F.level)) →
      DataReal S R (meaningOf S R) f F q (.function ds l' j ix x v)

variable {S : Signature} {R : Runtime} {F : Family} {f : Nat} {p q : Tm}
  {Γ : Ctx} {σ τ : Sub} {t x : Tm} {v : Val}

/-- the runtime test of a declared type is invariant under related substitutions. -/
theorem Env.real {i} (env : Env S R Γ σ τ) (ty : Linked S R Γ (.sort i) t t)
    (h : (meaningOf S R (t.subst σ)).real x v) : (meaningOf S R (t.subst τ)).real x v := by
  rw [(ty env.left env).meanings.2.chosen]
  exact h

/-- a realiser at one parameter spine works at the other spine. -/
theorem DataReal.move {mode} (h : DataReal S R (meaningOf S R) f F p mode)
    (d : Presentation S R f F) (params : SpineAt S R (bound F.params) blank p p q) :
    mode.Move S R f F p q := by
  induction h with
  | value member ctor red _ ih =>
    intro iy eq
    exact .value member ctor (red.convert eq) (ih [] _
      ⟨_, List.mem_of_getElem? member, _, List.mem_of_getElem? ctor, rfl⟩ (d.locals params))
  | done => intro _ _ _ _; exact .done
  | kept e real _ ih =>
    intro before l' inside loc
    have next := inside.next
    obtain ⟨_, m, _, c, shape⟩ := inside
    obtain ⟨_, sem⟩ := d.types _ _ (.ordinary m c shape)
    exact .kept (loc.env.change sem e) (loc.env.real sem real)
      (ih _ _ next (loc.ordinary d m c shape e))
  | dropped e _ ih =>
    intro before l' inside loc
    have next := inside.next
    obtain ⟨_, m, _, c, shape⟩ := inside
    exact .dropped (loc.env.change (d.types _ _ (.ordinary m c shape)).2 e)
      (ih _ _ next (loc.ordinary d m c shape e))
  | keptRec _ _ fn ih =>
    intro before l' inside loc
    have next := inside.next
    obtain ⟨_, m, _, c, shape⟩ := inside
    obtain ⟨_, mem⟩ := d.target m c shape
    exact .keptRec (fn _ _ loc (covered_domains m c shape) (fun _ _ h =>
      d.dataEqual mem params (d.indices (.child m c shape mem) h.env h.left)))
      (ih _ _ next loc.recursive)
  | droppedRec _ ih =>
    intro before l' inside loc
    exact .droppedRec (ih _ _ inside.next loc.recursive)
  | child _ ih =>
    intro Δ l' loc _ eq
    exact .child (ih _ (eq _ _ (by simpa using loc)))
  | keptArg _ ih =>
    intro Δ l' loc cover eq
    refine .keptArg fun z w e real n u val run => ?_
    have decl := cover.head
    obtain ⟨_, sem⟩ := d.types _ _ decl
    have prev := loc.env.symm.change sem e
    refine ih z w prev (loc.env.symm.real sem real) n u val run _ _
      (loc.keep d decl prev) cover.tail ?_
    intro σ τ h
    exact eq _ _ (by simpa using h)
  | droppedArg _ ih =>
    intro Δ l' loc cover eq
    refine .droppedArg fun z e => ?_
    have decl := cover.head
    have prev := loc.env.symm.change (d.types _ _ decl).2 e
    refine ih z prev _ _ (loc.keep d decl prev) cover.tail ?_
    intro σ τ h
    exact eq _ _ (by simpa using h)

end LambdaP.Full
