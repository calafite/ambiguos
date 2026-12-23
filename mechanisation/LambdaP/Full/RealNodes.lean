/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealChildren

/-!
# constructor realisation

a family may have parameters and indices, its ordinary fields may have any type depending on the
parameters and the earlier fields, and any field may be omitted: an omitted field is typed and
contributes nothing to the runtime tuple. a recursive field with binders is a function into the
family, realised by closures.
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor}
  {f j c k : Nat} {p ix a : Tm} {v : Val} {σ : Sub} {Γ : Ctx}

/-- every entry of a field telescope supplies its part of the node test. a function field is
realised by closures, whose applications are read by the model. -/
theorem Fielded.nodeFields {args : List Arg} {Δ : Ctx} {k : Nat} (hlen : Δ.length = k)
    (world : ModelWorld S R) (found : S.families f = some F)
    (target : ∀ m, (∃ b ds ix, Arg.recursive b ds m ix ∈ args) → ∃ N, F.members[m]? = some N)
    (dp : Judg S [] (.fields p (bound F.params) blank)) (above : Above F p Δ σ)
    (h : Fielded S R (entries f F.params.length k args) σ a v) :
    DataReal S R (meaningOf S R) f F p (.fields args σ a v) := by
  induction args generalizing σ a v Δ k with
  | nil => cases h; exact .done
  | cons x xs ih =>
    have targets : ∀ m, (∃ b ds ix, Arg.recursive b ds m ix ∈ xs) → ∃ N, F.members[m]? = some N := by
      rintro m ⟨b, ds, ix, mem⟩
      exact target m ⟨b, ds, ix, List.mem_cons_of_mem _ mem⟩
    cases x with
    | ordinary b t =>
      have next := above.cons (σ := σ) (Δ := Δ)
      cases h with
      | kept hk ty real tail =>
        have kb : b = true := hk
        subst kb
        exact .kept (Interprets.term world.model ty).chosen real
          (ih (Δ := Δ ++ [t]) (k := k + 1) (by simp [hlen]) targets
            (next _ t) tail)
      | dropped hk ty tail =>
        have kb : b = false := hk
        subst kb
        exact .dropped (Interprets.term world.model ty).chosen
          (ih (Δ := Δ ++ [t]) (k := k + 1) (by simp [hlen]) targets
            (next _ t) tail)
    | recursive b ds m ix =>
      obtain ⟨N, mem⟩ := target m ⟨_, _, _, List.mem_cons_self ..⟩
      cases h with
      | @kept e es b₀ x₀ s₀ w₀ v₀ hk ty real tail =>
        have kb : b = true := hk
        subst kb
        have ty' : Typed S x₀ (childType f p ds m ix σ) := by
          have := ty
          rw [← hlen] at this
          simpa only [Entry.type, entries, above.child f true ds m ix] using this
        have real' : Real S R (childType f p ds m ix σ) x₀ w₀ := by
          rw [← above.child f true ds m ix, hlen]; exact real
        exact .keptRec (Real.function world found dp ⟨N, mem⟩ ds ty' real')
          (ih hlen targets above tail)
      | dropped hk ty tail =>
        have kb : b = false := hk
        subst kb
        exact .droppedRec (ih hlen targets above tail)

/-- introduce a constructor from a realised field tuple. -/
theorem ModelWorld.node (h : ModelWorld S R) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (args : Fielded S R (entries f F.params.length 0 C.args) (p.spineSub blank) a v) :
    Real S R (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con (tag f j c) v) := by
  have m := List.mem_of_getElem? mem
  have t := List.mem_of_getElem? ctor
  have chk := h.sig.checked.family found
  have di := chk.result_fields mem ctor dp args.typed
  have ty := chk.form found mem dp di
  have typed := Judg.con found mem ctor dp args.typed ty
  have ps : Parameters S R F p := Interprets.fields h.model dp
  refine (h.data found mem dp di).mpr (.value mem ctor (.refl typed)
    (args.nodeFields (Δ := []) (k := 0) rfl h found ?_
      dp ps.above))
  rintro n ⟨b, ds, ix, slot⟩
  cases chk with
  | intro valid _ _ _ _ => exact ⟨_, List.getElem?_eq_getElem (valid M m C t b ds n ix slot)⟩

/-- realisation of an open constructor with arbitrary well typed field expressions. -/
theorem RealTerm.con (world : ModelWorld S R) (ext : Extends U S)
    (found : U.families f = some F) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (params : Judg U Γ (.fields p (bound F.params) blank))
    (ih : RealFields U S R Γ a (entries f F.params.length 0 C.args) (p.spineSub blank)) :
    RealTerm U S R Γ (.con f j c p a) (.data f j p (resultIndices f F C p a)) := by
  have decl := ext.families found
  intro σ ρ env e sub supply er n i v run
  rw [eraseWith] at er
  obtain ⟨_, a₁, er⟩ := bindCode er
  rw [found] at a₁
  cases a₁
  obtain ⟨_, a₂, er⟩ := bindCode er
  rw [mem] at a₂
  cases a₂
  obtain ⟨_, a₃, er⟩ := bindCode er
  rw [ctor] at a₃
  cases a₃
  obtain ⟨_, code, eq⟩ := bindCode er
  cases eq
  cases run with
  | con ev =>
    have fields := ih.fielded sub supply (by rw [entries_kept]; exact code) ev
    have dp : Judg S [] (.fields (p.subst σ) (bound F.params) blank) :=
      (params.extend ext).subst sub
    have base : (fun j => ((p.spineSub blank) j).subst σ) = (p.subst σ).spineSub blank :=
      spineSub_subst' σ p params.isSpine blank
    rw [base] at fields
    have node := world.node decl mem ctor dp fields
    rw [Tm.subst, resultIndices_subst σ f F C p a params.isSpine ih.typed.isSpine]
    exact node

end LambdaP.Full
