/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealSpines

/-!
# constructor realisation for shallow declarations

a shallow family has no indices, and its recursive fields have no binders. it may have parameters,
its ordinary fields may have any type depending on the parameters and the earlier fields, and any
field may be omitted: an omitted field is typed and contributes nothing to the runtime tuple.
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor}
  {f j c k : Nat} {p ix a : Tm} {v : Val} {σ : Sub} {Γ : Ctx}

/-- the chosen meaning of a member at typed parameters and indices tests runtime trees. -/
theorem ShallowWorld.data (h : ShallowWorld S R) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (dp : Judg S [] (.fields p (bound F.params) blank))
    (di : Judg S [] (.fields ix (bound M.indices) (p.spineSub blank))) :
    Real S R (.data f j p ix) a v ↔
      DataReal S R (meaningOf S R) f F p (.value j ix a v) := by
  obtain ⟨d⟩ := h.presentation found
  have ps : Parameters S R F p := Interprets.fields h.model dp
  have ixs : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix ix :=
    Interprets.fields h.model di
  unfold Real
  rw [(d.meaning mem ps ixs).chosen]
  rfl

/-- a recursive field without binders has the type of the family at the parameters. -/
theorem Shallow.fieldType {Δ : Ctx} {b : Bool} (above : Above F p Δ σ) :
    ((Arg.recursive b [] j Tm.nil).type f F.params.length Δ.length).subst σ =
      .data f j p .nil := by
  rw [above.child f b [] j Tm.nil]
  unfold LambdaP.Full.childType
  simp [pis, substTele, Tm.subst, Nat.add_zero, Tm.rename_id]

/-- every entry of a shallow field telescope supplies its part of the node test. -/
theorem Fielded.nodeFields {args : List Arg} {Δ : Ctx} {k : Nat} (hlen : Δ.length = k) (world : ShallowWorld S R)
    (found : S.families f = some F) (shallow : ∀ x ∈ args, x.Shallow)
    (target : ∀ m, (∃ b ds ix, Arg.recursive b ds m ix ∈ args) → ∃ N, F.members[m]? = some N)
    (dp : Judg S [] (.fields p (bound F.params) blank)) (above : Above F p Δ σ)
    (h : Fielded S R (entries f F.params.length k args) σ a v) :
    DataReal S R (meaningOf S R) f F p (.fields args σ a v) := by
  induction args generalizing σ a v Δ k with
  | nil => cases h; exact .done
  | cons x xs ih =>
    have direct := shallow x (by simp)
    have rest := fun y hy => shallow y (List.mem_cons_of_mem _ hy)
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
          (ih (Δ := Δ ++ [t]) (k := k + 1) (by simp [hlen]) rest targets (next _ t) tail)
      | dropped hk ty tail =>
        have kb : b = false := hk
        subst kb
        exact .dropped (Interprets.term world.model ty).chosen
          (ih (Δ := Δ ++ [t]) (k := k + 1) (by simp [hlen]) rest targets (next _ t) tail)
    | recursive b ds m ix =>
      obtain ⟨rfl, rfl⟩ := direct
      obtain ⟨N, mem⟩ := target m ⟨_, _, _, List.mem_cons_self ..⟩
      have di : Judg S [] (.fields .nil (bound N.indices) (p.spineSub blank)) := by
        rw [(world.shallow f F found N (List.mem_of_getElem? mem)).1]; exact .nil
      cases h with
      | @kept e es b₀ x₀ s₀ w₀ v₀ hk ty real tail =>
        have kb : b = true := hk
        subst kb
        have real' : Real S R (.data f m p .nil) x₀ w₀ := by
          rw [← Shallow.fieldType (f := f) (j := m) (b := true) above, hlen]; exact real
        exact .keptRec (.child ((world.data found mem dp di).mp real'))
          (ih hlen rest targets above tail)
      | dropped hk ty tail =>
        have kb : b = false := hk
        subst kb
        exact .droppedRec (ih hlen rest targets above tail)

/-- introduce a constructor from a realised field tuple. -/
theorem ShallowWorld.node (h : ShallowWorld S R) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (args : Fielded S R (entries f F.params.length 0 C.args) (p.spineSub blank) a v) :
    Real S R (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con (tag f j c) v) := by
  have m := List.mem_of_getElem? mem
  have t := List.mem_of_getElem? ctor
  obtain ⟨indices, methods⟩ := h.shallow f F found M m
  obtain ⟨result, all⟩ := methods C t
  have chk := h.sig.checked.family found
  have di : Judg S [] (.fields .nil (bound M.indices) (p.spineSub blank)) := by
    rw [indices]; exact .nil
  have ty := chk.form found mem dp di
  have e : resultIndices f F C p a = .nil := by rw [resultIndices, result]; rfl
  have typed := Judg.con found mem ctor dp args.typed (by rw [e]; exact ty)
  rw [e] at typed ⊢
  have ps : Parameters S R F p := Interprets.fields h.model dp
  refine (h.data found mem dp di).mpr (.value mem ctor (.refl typed)
    (args.nodeFields (Δ := []) (k := 0) rfl h found all ?_ dp ps.above))
  rintro n ⟨b, ds, ix, slot⟩
  cases chk with
  | intro valid _ _ _ _ => exact ⟨_, List.getElem?_eq_getElem (valid M m C t b ds n ix slot)⟩

/-- realisation of an open constructor with arbitrary well typed field expressions. -/
theorem RealTerm.con (world : ShallowWorld S R) (ext : Extends U S)
    (found : U.families f = some F) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (params : Judg U Γ (.fields p (bound F.params) blank))
    (ih : RealFields U S R Γ a (entries f F.params.length 0 C.args) (p.spineSub blank)) :
    RealTerm U S R Γ (.con f j c p a) (.data f j p (resultIndices f F C p a)) := by
  have decl := ext.families found
  obtain ⟨result, all⟩ := (world.shallow f F decl M (List.mem_of_getElem? mem)).2 C
    (List.mem_of_getElem? ctor)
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
    have e1 : resultIndices f F C p a = .nil := by rw [resultIndices, result]; rfl
    have e2 : resultIndices f F C (p.subst σ) (a.subst σ) = .nil := by
      rw [resultIndices, result]; rfl
    have node := world.node decl mem ctor dp fields
    rw [e2] at node
    rw [e1]
    exact node

end LambdaP.Full
