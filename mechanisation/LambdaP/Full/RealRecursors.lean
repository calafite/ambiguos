/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealMethod

/-!
# simultaneous realisation of plain recursors
-/

namespace LambdaP.Full

/-- the assertion for the three modes of the data realisation relation. -/
def RealClaim (S : Signature) (R : Runtime) (f : Nat) (ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) : RealMode → Prop
  | .value j ix a v => ix = .nil → Works S R f ms hs names fixed j a v
  | .fields args _ a v => (∀ arg ∈ args, arg.Plain) →
      ∃ xs, v = pack xs ∧ Prepared S R f ms hs names fixed args a xs
  | .function ds _ j ix x v => ds = [] → ix = .nil →
      (∃ m, ms.get j = some m) ∧ Typed S x (.data f j .nil .nil) ∧
        Real S R (.data f j .nil .nil) x v ∧ Works S R f ms hs names fixed j x v

variable {S U : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor}
  {f j c l : Nat} {ms hs s : Tm} {names : Nat → Name} {fixed : List Val} {P : Program}

/-- induction over a realised tree, simultaneously for every member. -/
theorem DataReal.calls {mode} (world : PlainWorld S R) (found : S.families f = some F)
    (h : CasesAt S R f F l .nil ms hs .nil ms hs)
    (branches : Branches S R f F ms hs names fixed)
    (data : DataReal S R (meaningOf S R) f F .nil mode) :
    RealClaim S R f ms hs names fixed mode := by
  induction data with
  | @value j ix a c C M p fields v mem ctor red _ ih =>
    intro eq
    subst ix
    obtain ⟨empty, members⟩ := world.plain f F found
    have params := (red.2.1.conInv found mem ctor).1
    rw [empty] at params
    have ep := params.fields_nil
    subst p
    obtain ⟨xs, rfl, ready⟩ := ih
      ((members M (List.mem_of_getElem? mem)).2 C (List.mem_of_getElem? ctor)).2
    exact ready.node world found h mem ctor red branches
  | done => intro _; exact ⟨[], rfl, .nil⟩
  | @kept t rest b x s w v ty real _ ih =>
    intro plain
    obtain ⟨ws, rfl, ready⟩ := ih (fun a g => plain a (List.mem_cons_of_mem _ g))
    have closed := (plain _ (List.mem_cons_self ..)).2
    have same : t.subst b = t := by rcases closed with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [same] at real ty
    exact ⟨w :: ws, rfl, .ordinary closed ty.1 real ready⟩
  | @keptRec ds j ix rest b x s w v _ _ child ih =>
    intro plain
    obtain ⟨_, rfl, rfl⟩ := plain _ (List.mem_cons_self ..)
    obtain ⟨get, ty, real, recur⟩ := child rfl rfl
    obtain ⟨ws, rfl, ready⟩ := ih (fun a g => plain a (List.mem_cons_of_mem _ g))
    exact ⟨w :: ws, rfl, .child get ty real recur ready⟩
  | dropped | droppedRec =>
    intro plain
    cases (plain _ (List.mem_cons_self ..)).1
  | child data ih =>
    intro _ eq
    subst eq
    refine ⟨?_, ?_, ?_, ih rfl⟩
    · cases data with
      | value mem =>
        obtain ⟨m, _, get, _⟩ := h.motives.motive mem
        exact ⟨m, get⟩
    · cases data with
      | value _ _ red => exact (red.2.2.endpoints world.sig .nil).1
    · cases data with
      | value mem ctor red rest => exact (world.data found mem).mpr (.value mem ctor red rest)
  | keptArg | droppedArg => intro eq; cases eq

/-- lookup of a method value in the order of the flattened constructors. -/
theorem Values.method (vals : Values S R (methodTele f F) (ms.spineSub blank) hs (pack fixed))
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C) :
    ∃ t w, hs.get (F.methodIndex j c) = some t ∧ fixed[F.methodIndex j c]? = some w ∧
      Typed S t ((methodType f F j c C).subst (ms.spineSub blank)) ∧
      Real S R ((methodType f F j c C).subst (ms.spineSub blank)) t w := by
  have atSlot : (methodTele f F)[F.methodIndex j c]? =
      some ⟨true, methodType f F j c C, false⟩ := by
    rw [methodTele, List.getElem?_map, Family.methodAt mem ctor]; rfl
  obtain ⟨t, w, get, look, ty, real⟩ := vals.get (by
    intro e h
    obtain ⟨⟨_, _, _⟩, _, rfl⟩ := List.mem_map.mp h
    rfl) atSlot
  rw [pack_look] at look
  exact ⟨t, w, get, look, ty, real⟩

/-- generated recursor branches apply the selected method to all the slots. -/
theorem PlainWorld.recBranches (world : PlainWorld P.sig R) (runs : P.Runs R)
    (found : P.sig.families f = some F) (size : fixed.length = F.constructors.length)
    (vals : Values P.sig R (methodTele f F) (ms.spineSub blank) hs (pack fixed)) :
    Branches P.sig R f F ms hs (recName f) fixed := by
  intro j M c C a xs t env v mem ctor len get feed call
  have body := runs.recursors f j
  rw [found] at body
  change _ = (F.members[j]?.bind fun M => some (recBody f F j M)) at body
  rw [mem] at body
  change _ = some (recBody f F j M) at body
  have code := call.global body
  unfold recBody at code
  dsimp only at code
  rw [← size] at code
  have chosen : (M.ctors.zipIdx.map fun (D, i) => recBranch f F j i D)[c]? =
      some (recBranch f F j c C) := by
    rw [List.getElem?_map, List.getElem?_zipIdx, ctor]; simp
  have run := code.branch chosen
  obtain ⟨u, w, gu, look, ty, real⟩ := vals.method mem ctor
  rw [get] at gu
  cases gu
  have all := (((world.plain f F found).2 M (List.mem_of_getElem? mem)).2 C
    (List.mem_of_getElem? ctor)).2
  unfold recBranch at run
  dsimp only at run
  rw [retained_plain all, ← size] at run
  apply feed.run world.model ty (e := .var (C.args.length + 1 +
      (fixed.length - 1 - F.methodIndex j c)))
  · intro _ _ _ ev
    cases ev with
    | var slot =>
      rw [← len, branch_fixed xs _ look] at slot
      cases slot
      exact real
  · rw [List.filterMap_append, fieldSlots_plain all, positions_zero]
    exact run

/-- realisation of all open eliminations in a program prefix. -/
theorem PlainWorld.recursors (world : PlainWorld P.sig R) (runs : P.Runs R)
    (ext : Extends U P.sig) : Recursors U P.sig R := by
  intro Γ f F j M p ms hs ix s l m decl mem get dp dm dh di ds methods major
  have found := ext.families decl
  obtain ⟨empty, members⟩ := world.plain f F found
  rw [empty] at dp
  rw [(members M (List.mem_of_getElem? mem)).1] at di
  obtain rfl := dp.fields_nil
  obtain rfl := di.fields_nil
  intro σ ρ env e sub supply er n u v ev
  rw [eraseWith] at er
  obtain ⟨_, _, eh, es, rfl⟩ := binaryCode er
  have call := Invoke.done (R := R) (env := env) (v := v) ⟨_, _, ev⟩
  obtain ⟨w, arg, fn⟩ := call.app
  obtain ⟨fixed, vals, len, invoke⟩ := methods.methods sub supply eh fn
  rw [methodTele, List.length_map] at len
  have data := (world.data found mem).mp (arg.real (major sub supply es))
  have dms := (dm.extend ext).subst sub
  have dhs := (dh.extend ext).subst sub
  simp only [Form.subst, Tm.spineSub, blank, Tm.subst, spineSub_subst' σ ms dm.isSpine] at dms dhs vals
  have casesAt : CasesAt P.sig R f F l .nil (ms.subst σ) (hs.subst σ) .nil (ms.subst σ) (hs.subst σ) :=
    ⟨by rw [empty]; exact .nil, Interprets.fields world.model dms, Interprets.fields world.model dhs⟩
  have work := data.calls world found casesAt (world.recBranches runs found len vals) rfl
  have out := work.2 invoke
  rw [resultAt, get_subst σ ms j m get] at out
  exact out

end LambdaP.Full
