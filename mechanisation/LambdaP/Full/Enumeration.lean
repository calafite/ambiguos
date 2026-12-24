/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Iota

/-!
# elimination for families of nullary constructors
-/

namespace LambdaP.Full

/-- constructors may specify indices and parameters but take no fields. -/
def Fieldless (F : Family) : Prop :=
  ∀ M ∈ F.members, ∀ C ∈ M.ctors, C.args = []

variable {S : Signature} {R : Runtime} {F : Family} {f j l c : Nat} {M : Member} {C : Ctor}
  {p ms hs q mt ht ix iy s t : Tm}

/-- a nullary method already has the instantiated motive as its type. -/
theorem CasesAt.nullary (h : CasesAt S R f F l p ms hs q mt ht)
    (mem : F.members[j]? = some M) (_ctor : M.ctors[c]? = some C)
    (empty : C.args = []) (shape : C.result.IsSpine) :
    (methodType f F j c C).subst (ms.spineSub (p.spineSub blank)) =
      resultAt ms j (resultIndices f F C p .nil) (.con f j c p .nil) := by
  obtain ⟨m, _, get, _⟩ := h.motives.motive mem
  have size := h.motives.first.1.fields_length
  rw [motive_length] at size
  have base : (fun i => ms.spineSub (p.spineSub blank) (i + F.members.length)) =
      p.spineSub blank := by
    rw [← size]
    exact funext (Tm.spine_tail h.motives.first.1.isSpine _)
  have vars : (varSpine F.params.length F.members.length).subst
      (ms.spineSub (p.spineSub blank)) = p := by
    rw [← size, Tm.spine_offset h.motives.first.1.isSpine,
      ← h.params.first.1.bound_length, Tm.spine_vars h.params.first.1.isSpine]
  have slot := Tm.spine_get h.motives.first.1.isSpine get (p.spineSub blank)
  rw [size] at slot
  have idx := shape.rename (· + F.members.length)
  simp only [methodType, empty, List.length_nil, List.map_nil, List.reverse_nil,
    recursives, fieldBinders, hypothesisBinders, pis, Nat.zero_add, Nat.add_zero,
    skip, Tm.subst, vars, resultAt, get, Option.getD_some, resultIndices, entries, fieldSub]
  rw [apps_subst _ _ idx, Tm.subst, slot, Tm.subst_rename, base]
  simp only [varSpine, Tm.subst]

/-- the elimination test when there are no fields or recursive hypotheses. -/
theorem Presentation.fieldless (d : Presentation S R f F) (sig : Ordered S)
    (nullary : Fieldless F) : Eliminates S R f F := by
  intro j M l p ms hs q mt ht ix iy s t mem h inds major
  have ty := d.meaning mem h.params.self inds.self
  have rel := (major.atMeaning ty).2.2.2
  change DataRel S (meaningOf S R) f F p (.value j ix s t) at rel
  cases rel with
  | @value _ _ _ _ c C N u a v b mem' ctor ep _ one two args result _ =>
    rw [mem] at mem'
    cases mem'
    have empty := nullary M (List.mem_of_getElem? mem) C (List.mem_of_getElem? ctor)
    rw [empty] at args
    cases args
    obtain ⟨w, w', get, get', method⟩ := h.methods.method mem ctor
    have shape : C.result.IsSpine := by
      cases d.check with
      | intro _ _ _ _ uses =>
        exact (uses _ _ _ (.result (List.mem_of_getElem? mem) (List.mem_of_getElem? ctor))).isSpine
    rw [h.nullary mem ctor empty shape] at method
    refine h.iota d sig mem ctor inds major.checked.equal ep one two ?_ result get get' ?_
    · rw [empty]; exact .nil
    · simpa only [elimReduct, empty, entries, recursives, hypotheses, List.map_nil, apps]
        using method

/-- the full family operation for any block of nullary constructors. -/
theorem Presentation.enumeration (d : Presentation S R f F) (sig : Ordered S)
    (nullary : Fieldless F) : F.Model S R f := d.model sig (d.fieldless sig nullary)

end LambdaP.Full
