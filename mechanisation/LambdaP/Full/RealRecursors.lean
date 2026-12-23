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

/-- the assertion for the three modes of the data realisation relation, at parameters `p`. the
semantic relation of the term to itself supplies the typing of every field, omitted or not, over
the parameters of the type. -/
def RealClaim (S : Signature) (R : Runtime) (f : Nat) (F : Family) (p ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) : RealMode → Prop
  | .value j ix a v => DataRel S (meaningOf S R) f F p (.value j ix a a) →
      Works S R f ms hs names fixed p j ix a v
  | .fields args b a v => (∀ arg ∈ args, arg.Flat) →
      (∀ m, (∃ k ds ix, Arg.recursive k ds m ix ∈ args) → ∃ N, F.members[m]? = some N) →
      DataRel S (meaningOf S R) f F p (.fields args b b a a) →
      ∃ xs, v = pack xs ∧ Prepared S R f ms hs names fixed p b args a xs
  | .function ds b j ix x v => ds = [] →
      DataRel S (meaningOf S R) f F p (.value j (ix.subst b) x x) →
      (∃ m, ms.get j = some m) ∧ Typed S x (.data f j p (ix.subst b)) ∧
        Real S R (.data f j p (ix.subst b)) x v ∧ Works S R f ms hs names fixed p j (ix.subst b) x v

variable {S U : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor}
  {f j c l : Nat} {ms hs s p : Tm} {names : Nat → Name} {fixed : List Val} {P : Program}

/-- a recursive field without binders has the type of the member at the substituted indices. -/
theorem childType_flat {b : Sub} {ix : Tm} :
    childType f p [] j ix b = .data f j p (ix.subst b) := by
  simp only [LambdaP.Full.childType, pis, substTele, List.length_nil, Nat.add_zero, Tm.rename_id,
    Sub.upN]

/-- the semantic relation of a member of a family at typed parameters and indices is the data
relation. -/
theorem FlatWorld.rel {a b : Tm} {ix : Tm} (world : FlatWorld S R)
    (found : S.families f = some F) (mem : F.members[j]? = some M)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (di : Judg S [] (.fields ix (bound M.indices) (p.spineSub blank)))
    (r : Related S R (.data f j p ix) a b) :
    DataRel S (meaningOf S R) f F p (.value j ix a b) := by
  obtain ⟨d⟩ := world.presentation found
  have ps : Parameters S R F p := Interprets.fields world.model dp
  have ixs : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix ix :=
    Interprets.fields world.model di
  obtain ⟨_, _, m, e⟩ := r
  have same := (d.meaning mem ps ixs).unique m
  rw [← same] at e
  exact e.2.2.2

/-- the eliminator at a typed child is typed at the result of its motive. -/
theorem CasesAt.elimTyped {x ix : Tm} {N : Member} (world : FlatWorld S R)
    (found : S.families f = some F) (h : CasesAt S R f F l p ms hs p ms hs)
    (mem : F.members[j]? = some N) (tx : Typed S x (.data f j p ix)) :
    Typed S (.elim f j p ms hs ix x) (resultAt ms j ix x) := by
  obtain ⟨_, tyD⟩ := tx.regular world.sig .nil
  obtain ⟨_, di⟩ := tyD.dataInv found mem
  exact ((h.equal found mem (Interprets.fields world.model di) (.reflexive tx)).endpoints
    world.sig .nil).1

/-- induction over a realised tree, simultaneously for every member. -/
theorem DataReal.calls {mode} (world : FlatWorld S R) (found : S.families f = some F)
    (h : CasesAt S R f F l p ms hs p ms hs)
    (branches : Branches S R f F p ms hs names fixed)
    (data : DataReal S R (meaningOf S R) f F p mode) :
    RealClaim S R f F p ms hs names fixed mode := by
  have dp := h.params.first.1
  induction data with
  | @value j ix a c C M p₁ fields v mem ctor red _ ih =>
    intro rel
    have chk := world.sig.checked.family found
    cases rel with
    | @value j' ix' a' b' c' C' M' q₁ b₁ q₂ b₂ memR ctorR pe pe' redR redR' fr sp sp' =>
      rw [mem] at memR
      cases memR
      have value₂ := Steps.unique S redR.1 (v := .con f j c' q₂ b₂) trivial trivial redR'.1
      injection value₂ with _ _ _ hp₂ ha₂
      subst hp₂ ha₂
      have value := Steps.unique S red.1 (v := .con f j c' q₁ b₁) trivial trivial redR.1
      injection value with _ _ hc hp ha
      subst hc hp ha
      rw [ctor] at ctorR
      cases ctorR
      obtain ⟨xs, rfl, ready⟩ := ih (fun x g => world.flat f F found M (List.mem_of_getElem? mem) C
        (List.mem_of_getElem? ctor) x g)
        (by
          rintro n ⟨b, ds, ix, slot⟩
          cases chk with
          | intro valid _ _ _ _ =>
            exact ⟨_, List.getElem?_eq_getElem (valid M (List.mem_of_getElem? mem) C
              (List.mem_of_getElem? ctor) b ds n ix slot)⟩) fr
      have args := ready.typed (Δ := []) rfl (Parameters.above h.params)
      exact ready.node world found h mem ctor
        (world.conEqual found mem ctor dp args pe sp red) sp branches
  | done => intro _ _ _; exact ⟨[], rfl, .nil⟩
  | @kept t rest b x s w v ty real _ ih =>
    intro flat targets rel
    cases rel with
    | ordinary el more =>
      obtain ⟨ws, rfl, ready⟩ := ih (fun a g => flat a (List.mem_cons_of_mem _ g))
        (fun m ⟨k, ds, ix, g⟩ => targets m ⟨k, ds, ix, List.mem_cons_of_mem _ g⟩) more
      exact ⟨w :: ws, rfl, .ordinary ty.1 real ready⟩
  | @dropped t rest b x s v ty _ ih =>
    intro flat targets rel
    cases rel with
    | ordinary el more =>
      obtain ⟨ws, rfl, ready⟩ := ih (fun a g => flat a (List.mem_cons_of_mem _ g))
        (fun m ⟨k, ds, ix, g⟩ => targets m ⟨k, ds, ix, List.mem_cons_of_mem _ g⟩) more
      exact ⟨ws, rfl, .erased ty.1 ready⟩
  | @keptRec ds j ix rest b x s w v _ _ child ih =>
    intro flat targets rel
    obtain rfl := flat _ (List.mem_cons_self ..)
    cases rel with
    | recursive node el more =>
      obtain ⟨get, ty, real, recur⟩ := child rfl (node _ _ _ _ .nil)
      obtain ⟨ws, rfl, ready⟩ := ih (fun a g => flat a (List.mem_cons_of_mem _ g))
        (fun m ⟨k, ds, ix, g⟩ => targets m ⟨k, ds, ix, List.mem_cons_of_mem _ g⟩) more
      exact ⟨w :: ws, rfl, .child get ty real recur ready⟩
  | @droppedRec ds j ix rest b x s v _ ih =>
    intro flat targets rel
    obtain rfl := flat _ (List.mem_cons_self ..)
    obtain ⟨N, mem⟩ := targets j ⟨_, _, _, List.mem_cons_self ..⟩
    cases rel with
    | recursive node el more =>
      obtain ⟨ws, rfl, ready⟩ := ih (fun a g => flat a (List.mem_cons_of_mem _ g))
        (fun m ⟨k, ds, ix, g⟩ => targets m ⟨k, ds, ix, List.mem_cons_of_mem _ g⟩) more
      have tx : Typed S x (.data f j p (ix.subst b)) := by
        have := el.1
        rwa [childType_flat] at this
      obtain ⟨m, _, get, _⟩ := h.motives.motive mem
      exact ⟨ws, rfl, .erasedChild ⟨m, get⟩ tx (h.elimTyped world found mem tx) ready⟩
  | @child b j indices x v data ih =>
    intro _ rel
    have shape := ih rel
    refine ⟨?_, ?_, ?_, shape⟩
    · cases data with
      | value mem =>
        obtain ⟨m, _, get, _⟩ := h.motives.motive mem
        exact ⟨m, get⟩
    · cases data with
      | value _ _ red => exact (red.2.2.endpoints world.sig .nil).1
    · cases data with
      | @value _ _ _ _ _ M₀ _ _ _ mem ctor red rest =>
        obtain ⟨_, tyD⟩ := (red.2.2.endpoints world.sig .nil).1.regular world.sig .nil
        obtain ⟨_, di⟩ := tyD.dataInv found mem
        exact (world.data found mem dp di).mpr (.value mem ctor red rest)
  | keptArg | droppedArg => intro eq; cases eq

/-- substituting in the result of a motive. -/
theorem resultAt_subst (σ : Sub) {ms ix s m : Tm} {j : Nat} (get : ms.get j = some m)
    (sp : ix.IsSpine) :
    (Tm.app true (apps m [] ix) s).subst σ =
      resultAt (ms.subst σ) j (ix.subst σ) (s.subst σ) := by
  unfold resultAt
  rw [get_subst σ ms j m get]
  simp only [Option.getD, Tm.subst]
  rw [apps_subst σ ix sp]

/-- lookup of a method value in the order of the flattened constructors. -/
theorem Values.method (vals : Values S R (methodTele f F) (ms.spineSub (p.spineSub blank)) hs
      (pack fixed))
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C) :
    ∃ t w, hs.get (F.methodIndex j c) = some t ∧ fixed[F.methodIndex j c]? = some w ∧
      Typed S t ((methodType f F j c C).subst (ms.spineSub (p.spineSub blank))) ∧
      Real S R ((methodType f F j c C).subst (ms.spineSub (p.spineSub blank))) t w := by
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
theorem FlatWorld.recBranches (world : FlatWorld P.sig R) (runs : P.Runs R)
    (found : P.sig.families f = some F) (size : fixed.length = F.constructors.length)
    (vals : Values P.sig R (methodTele f F) (ms.spineSub (p.spineSub blank)) hs (pack fixed)) :
    Branches P.sig R f F p ms hs (recName f) fixed := by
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
  unfold recBranch at run
  dsimp only at run
  rw [← size] at run
  apply feed.run world.model ty (e := .var (retained C.args + 1 +
      (fixed.length - 1 - F.methodIndex j c)))
  · intro _ _ _ ev
    cases ev with
    | var slot =>
      rw [← len, branch_fixed xs _ look] at slot
      cases slot
      exact real
  · rw [List.filterMap_append, fieldSlots_keptSlots, keptSlots_zero, ← List.range_eq_range']
    exact run

/-- realisation of all open eliminations in a program prefix. -/
theorem FlatWorld.recursors (world : FlatWorld P.sig R) (runs : P.Runs R)
    (ext : Extends U P.sig) : Recursors U P.sig R := by
  intro Γ f F j M p ms hs ix s l m decl mem get dp dm dh di ds methods major
  have found := ext.families decl
  intro σ ρ env e sub supply er n u v ev
  rw [eraseWith] at er
  obtain ⟨_, _, eh, es, rfl⟩ := binaryCode er
  have call := Invoke.done (R := R) (env := env) (v := v) ⟨_, _, ev⟩
  obtain ⟨w, arg, fn⟩ := call.app
  obtain ⟨fixed, vals, len, invoke⟩ := methods.methods sub supply eh fn
  rw [methodTele, List.length_map] at len
  have dp' : Judg P.sig [] (.fields (p.subst σ) (bound F.params) blank) := (dp.extend ext).subst sub
  have base : (fun n => ((p.spineSub blank) n).subst σ) = (p.subst σ).spineSub blank :=
    spineSub_subst' σ p dp.isSpine blank
  have di' : Judg P.sig [] (.fields (ix.subst σ) (bound M.indices) ((p.subst σ).spineSub blank)) := by
    have := (di.extend ext).subst sub
    simp only [Form.subst] at this
    rwa [base] at this
  have typedS : Typed P.sig (s.subst σ) (.data f j (p.subst σ) (ix.subst σ)) := by
    have := (ds.extend ext).subst sub
    exact this
  have data := (world.data found mem dp' di').mp (arg.real (major sub supply es))
  have msub : (fun n => ((ms.spineSub (p.spineSub blank)) n).subst σ) =
      (ms.subst σ).spineSub ((p.subst σ).spineSub blank) := by
    rw [spineSub_subst' σ ms dm.isSpine, base]
  have dms : Judg P.sig [] (.fields (ms.subst σ) (motiveTele f F l 0 F.members)
      ((p.subst σ).spineSub blank)) := by
    have := (dm.extend ext).subst sub
    simp only [Form.subst] at this
    rwa [base] at this
  have dhs : Judg P.sig [] (.fields (hs.subst σ) (methodTele f F)
      ((ms.subst σ).spineSub ((p.subst σ).spineSub blank))) := by
    have := (dh.extend ext).subst sub
    simp only [Form.subst] at this
    rwa [msub] at this
  rw [msub] at vals
  have casesAt : CasesAt P.sig R f F l (p.subst σ) (ms.subst σ) (hs.subst σ) (p.subst σ)
      (ms.subst σ) (hs.subst σ) :=
    ⟨Interprets.fields world.model dp', Interprets.fields world.model dms,
      Interprets.fields world.model dhs⟩
  have rel := world.rel found mem dp' di' (Interprets.term world.model typedS)
  have work := data.calls world found casesAt (world.recBranches runs found len vals) rel
  have out := work.2 invoke
  rw [resultAt_subst σ get di.isSpine]
  exact out

end LambdaP.Full
