/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealSpines

/-!
# constructor realisation for direct declarations

a direct family has no parameters and no indices. its fields have closed types, and its recursive
fields have no binders. any field may be omitted: an omitted field is typed and contributes
nothing to the runtime tuple.
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor}
  {f j c k : Nat} {p a : Tm} {v : Val} {σ : Sub} {Γ : Ctx}

/-- the chosen meaning of a direct member tests runtime trees at empty parameters. -/
theorem DirectWorld.data (h : DirectWorld S R) (found : S.families f = some F)
    (mem : F.members[j]? = some M) :
    Real S R (.data f j .nil .nil) a v ↔
      DataReal S R (meaningOf S R) f F .nil (.value j .nil a v) := by
  obtain ⟨d⟩ := h.presentation found
  obtain ⟨params, members⟩ := h.direct f F found
  have ps : Parameters S R F .nil := by unfold Parameters; rw [params]; exact .nil
  have ix : SpineAt S R (bound M.indices) (Tm.nil.spineSub blank) .nil .nil .nil := by
    rw [(members M (List.mem_of_getElem? mem)).1]; exact .nil
  unfold Real
  rw [(d.meaning mem ps ix).chosen]
  rfl

/-- every entry of a direct field telescope supplies its part of the node test. -/
theorem Fielded.nodeFields {args : List Arg} (world : DirectWorld S R)
    (found : S.families f = some F) (all : ∀ x ∈ args, x.Direct)
    (target : ∀ m, (∃ b ds ix, Arg.recursive b ds m ix ∈ args) → ∃ N, F.members[m]? = some N)
    (h : Fielded S R (entries f 0 k args) σ a v) :
    DataReal S R (meaningOf S R) f F .nil (.fields args σ a v) := by
  induction args generalizing σ a v k with
  | nil => cases h; exact .done
  | cons x xs ih =>
    have direct := all x (by simp)
    have rest := fun y hy => all y (List.mem_cons_of_mem _ hy)
    have targets : ∀ m, (∃ b ds ix, Arg.recursive b ds m ix ∈ xs) → ∃ N, F.members[m]? = some N := by
      rintro m ⟨b, ds, ix, mem⟩
      exact target m ⟨b, ds, ix, List.mem_cons_of_mem _ mem⟩
    cases x with
    | ordinary b t =>
      cases h with
      | kept hk ty real tail =>
        have kb : b = true := hk
        subst kb
        exact .kept (Interprets.term world.model ty).chosen real (ih rest targets tail)
      | dropped hk ty tail =>
        have kb : b = false := hk
        subst kb
        exact .dropped (Interprets.term world.model ty).chosen (ih rest targets tail)
    | recursive b ds m ix =>
      obtain ⟨rfl, rfl⟩ := direct
      obtain ⟨_, mem⟩ := target m ⟨_, _, _, List.mem_cons_self ..⟩
      cases h with
      | kept hk ty real tail =>
        have kb : b = true := hk
        subst kb
        exact .keptRec (.child ((world.data found mem).mp real)) (ih rest targets tail)
      | dropped hk ty tail =>
        have kb : b = false := hk
        subst kb
        exact .droppedRec (ih rest targets tail)

/-- introduce a constructor from a realised field tuple. -/
theorem DirectWorld.node (h : DirectWorld S R) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (args : Fielded S R (entries f F.params.length 0 C.args) blank a v) :
    Real S R (.data f j .nil .nil) (.con f j c .nil a) (.con (tag f j c) v) := by
  obtain ⟨params, members⟩ := h.direct f F found
  have m := List.mem_of_getElem? mem
  have t := List.mem_of_getElem? ctor
  obtain ⟨indices, methods⟩ := members M m
  obtain ⟨result, all⟩ := methods C t
  have chk := h.sig.checked.family found
  have dp : Judg S [] (.fields .nil (bound F.params) blank) := by rw [params]; exact .nil
  have di : Judg S [] (.fields .nil (bound M.indices) blank) := by rw [indices]; exact .nil
  have ty := chk.form found mem dp di
  have e : resultIndices f F C .nil a = .nil := by rw [resultIndices, result]; rfl
  have typed := Judg.con found mem ctor dp args.typed (by rw [e]; exact ty)
  rw [e] at typed
  rw [params, List.length_nil] at args
  refine (h.data found mem).mpr (.value mem ctor (.refl typed) (args.nodeFields h found all ?_))
  rintro n ⟨b, ds, ix, slot⟩
  cases chk with
  | intro valid _ _ _ _ => exact ⟨_, List.getElem?_eq_getElem (valid M m C t b ds n ix slot)⟩

/-- realisation of an open constructor with arbitrary well typed field expressions. -/
theorem RealTerm.con (world : DirectWorld S R) (ext : Extends U S)
    (found : U.families f = some F) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (params : Judg U Γ (.fields p (bound F.params) blank))
    (ih : RealFields U S R Γ a (entries f F.params.length 0 C.args) (p.spineSub blank)) :
    RealTerm U S R Γ (.con f j c p a) (.data f j p (resultIndices f F C p a)) := by
  have decl := ext.families found
  obtain ⟨empty, members⟩ := world.direct f F decl
  obtain ⟨result, all⟩ := (members M (List.mem_of_getElem? mem)).2 C (List.mem_of_getElem? ctor)
  rw [empty] at params
  have ep := params.fields_nil
  subst p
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
    rw [resultIndices, result]
    exact world.node decl mem ctor fields

end LambdaP.Full
