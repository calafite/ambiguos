/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealArguments

/-!
# realisation of the method instance
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor}
  {f j c l : Nat} {ms hs a t s p : Tm} {names : Nat → Name} {fixed xs : List Val}

/-- a telescope application at the precise type and reduct of the iota rule. -/
theorem Prepared.method (world : ModelWorld S R) (found : S.families f = some F)
    (h : CasesAt S R f F l p ms hs p ms hs)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (args : Judg S [] (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank)))
    (ready : Prepared S R f ms hs names fixed p (p.spineSub blank) C.args a xs) (t : Tm) :
    Feed S R (branchEnv fixed (tag f j c) (pack xs))
      ((methodType f F j c C).subst (ms.spineSub (p.spineSub blank))) t
      (fieldSlots C.args ++ calls names fixed.length C.args)
      (resultAt ms j (resultIndices f F C p a) (.con f j c p a)) (elimReduct f F C p ms hs a t) := by
  have inM := List.mem_of_getElem? mem
  have inC := List.mem_of_getElem? ctor
  obtain ⟨d⟩ := world.presentation found
  obtain ⟨size, asp, alen⟩ := ready.lengths
  have msp := h.motives.first.1.isSpine
  have mlen : ms.length = F.members.length := by
    have size := h.motives.first.1.fields_length
    rwa [motive_length] at size
  have reidx : hypotheses f p ms hs (p.spineSub blank) a (recursives [] 0 C.args)
      (entries f F.params.length 0 C.args) = hypSpine f p ms hs C.args (p.spineSub blank) a :=
    hypotheses_reindex f F p ms hs (p.spineSub blank) a C.args asp alen C.args [] rfl
  have hsp : (hypSpine f p ms hs C.args (p.spineSub blank) a).IsSpine := by
    rw [← reidx]; exact hypotheses_spine _ _ _ _ _ _ _ _
  have hlen : (hypSpine f p ms hs C.args (p.spineSub blank) a).length =
      (recursives [] 0 C.args).length := by
    rw [← reidx]; exact hypotheses_length _ _ _ _ _ _ _ _
  obtain ⟨m, _, slot, _⟩ := h.motives.motive mem
  have agrees := Agrees.fields (S := S) (R := R) (f := f) C.args (before := [])
    (Agrees.start msp mlen (p.spineSub blank)) (Interprets.fields world.model args)
  obtain ⟨shape, scope⟩ := (world.sig.checked.family found).resultShape inM inC
  have body := methodBody_inst (f := f) (c := c) (F := F) (C := C) (p := p) (a := a)
    (hsp := hypSpine f p ms hs C.args (p.spineSub blank) a) (m := m) shape scope
    h.params.first.1.bound_length h.params.first.1.isSpine msp mlen asp alen hsp hlen slot agrees
  have final : (methodResult f F j c C).subst
      ((hypSpine f p ms hs C.args (p.spineSub blank) a).spineSub
        (a.spineSub (ms.spineSub (p.spineSub blank)))) =
      resultAt ms j (resultIndices f F C p a) (.con f j c p a) := body
  have first := ready.fields (env := branchEnv fixed (tag f j c) (pack xs)) d
    (T := methodInner f F j c C) (t := t) (before := []) (σ := ms.spineSub (p.spineSub blank))
    (start := 0) ⟨M, inM, C, inC, rfl⟩ (Parameters.above h.params)
    (Agrees.start msp mlen (p.spineSub blank))
    (by intro i w g; rw [Nat.zero_add]; exact pack_field _ g)
  rw [methodInner_eq] at first
  have last := ready.hyps world d h (label := tag f j c) (T := methodResult f F j c C)
    (t := apps t (C.args.map Arg.kept) a) (xs := xs) (rs := 0) (done := 0) (n := C.args.length)
    (σb := ms.spineSub (p.spineSub blank)) (β := a.spineSub (ms.spineSub (p.spineSub blank)))
    (τ := a.spineSub (ms.spineSub (p.spineSub blank))) (before := [])
    (by simp) ⟨M, inM, C, inC, rfl⟩ (Agrees.start msp mlen (p.spineSub blank))
    (d.locals h.params) rfl (fun _ => rfl) (by intro i w g; rwa [Nat.zero_add])
    (by
      intro k u g
      have key := Tm.spine_get msp g (p.spineSub blank)
      rw [mlen] at key
      rw [show C.args.length + (F.members.length - 1 - k) =
        (F.members.length - 1 - k) + a.length by omega, Tm.spine_tail asp]
      exact key)
    (fun k u g => Tm.get_scoped h.motives.first.1.fields_scoped g)
  rw [size] at last
  rw [final] at last
  rw [methodType_eq, fieldSlots_keptSlots, calls_reqSlots]
  unfold elimReduct
  change Feed _ _ _ _ _ _ _ (apps _ _ (hypotheses f p ms hs (p.spineSub blank) a _ _))
  rw [reidx]
  exact first.append last

/-- the branch obligation common to a recursor and a structural block. -/
def Branches (S : Signature) (R : Runtime) (f : Nat) (F : Family) (p ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) : Prop :=
  ∀ {j M c C a} {xs : List Val} {t env v}, F.members[j]? = some M → M.ctors[c]? = some C →
    xs.length = retained C.args → hs.get (F.methodIndex j c) = some t →
    Feed S R (branchEnv fixed (tag f j c) (pack xs))
      ((methodType f F j c C).subst (ms.spineSub (p.spineSub blank))) t
      (fieldSlots C.args ++ calls names fixed.length C.args)
      (resultAt ms j (resultIndices f F C p a) (.con f j c p a)) (elimReduct f F C p ms hs a t) →
    Invoke R env (.glob (names j)) (fixed ++ [.con (tag f j c) (pack xs)]) v →
    Real S R (resultAt ms j (resultIndices f F C p a) (.con f j c p a))
      (elimReduct f F C p ms hs a t) v

/-- a scrutinee which reduces to a constructor of equal parameters is convertible to the
constructor at the parameters of its type, at the indices of the type. -/
theorem ModelWorld.conEqual {p₁ ix : Tm} (world : ModelWorld S R) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (args : Judg S [] (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank)))
    (pe : Judg S [] (.fieldsEqual p p₁ (bound F.params) blank))
    (sp : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix)
    (red : Reduces S s (.con f j c p₁ a) (.data f j p ix)) :
    Equal S s (.con f j c p a) (.data f j p ix) := by
  have chk := world.sig.checked.family found
  obtain ⟨l, r, tele⟩ := sp
  have idx := chk.result_fields mem ctor dp args
  have ty := chk.form found mem dp idx
  have eT : Equal S (.data f j p (resultIndices f F C p a)) (.data f j p ix) (.sort F.level) :=
    .dataCong found mem dp.fields_refl tele.fieldsEqual ty
  have same := Judg.conCong found mem ctor pe args.fields_refl ty
  exact .trans red.2.2 (.convEq (.symm same) eT)

/-- the reduct at a node agrees with the elimination of the scrutinee: a realiser of the first
realises the second. the indices of the constructed value are related to those of the scrutinee by
the data relation. -/
theorem Prepared.back (world : ModelWorld S R) (found : S.families f = some F)
    (h : CasesAt S R f F l p ms hs p ms hs)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (red : Equal S s (.con f j c p a) (.data f j p ix))
    (sp : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix)
    (ready : Prepared S R f ms hs names fixed p (p.spineSub blank) C.args a xs) :
    ∃ t, hs.get (F.methodIndex j c) = some t ∧
      Typed S t ((methodType f F j c C).subst (ms.spineSub (p.spineSub blank))) ∧
      Typed S (.elim f j p ms hs ix s) (resultAt ms j ix s) ∧
      ∀ {v}, Real S R (resultAt ms j (resultIndices f F C p a) (.con f j c p a))
        (elimReduct f F C p ms hs a t) v →
        Real S R (resultAt ms j ix s) (.elim f j p ms hs ix s) v := by
  have dp := h.params.first.1
  have args := ready.typed (Δ := []) rfl (Parameters.above h.params)
  obtain ⟨t, _, get, _, method⟩ := h.methods.method mem ctor
  have feed := ready.method world found h mem ctor args t
  obtain ⟨left, right, _⟩ := red.endpoints world.sig .nil
  obtain ⟨_, tyD⟩ := left.regular world.sig .nil
  obtain ⟨_, di⟩ := tyD.dataInv found mem
  have inds := Interprets.fields world.model di
  have eq := h.equal found mem inds red
  obtain ⟨left', right', _⟩ := eq.endpoints world.sig .nil
  have major := Interprets.equality world.model red
  have change := h.result mem inds major
  obtain ⟨d⟩ := world.presentation found
  have chk := world.sig.checked.family found
  have idx := chk.result_fields mem ctor dp args
  have conTy := Judg.con found mem ctor dp args (chk.form found mem dp idx)
  have change2 := h.result mem (d.spine h.params mem sp) (Interprets.term world.model conTy)
  have step := Judg.iota found mem ctor get h.params.first.1.isSpine args.isSpine right'
    (.conv (feed.typed method.checked.left)
      (.symm (.trans change.checked.equal (.symm change2.checked.equal))))
  refine ⟨t, get, method.checked.left, left', ?_⟩
  intro v real
  exact ((real.cast change2).cast change.symm).equal world.model (.symm (.trans eq step))

/-- the node agrees with the scrutinee and the method with the elimination. the indices of the
constructed value are related to those of the scrutinee by the data relation. -/
theorem Prepared.node (world : ModelWorld S R) (found : S.families f = some F)
    (h : CasesAt S R f F l p ms hs p ms hs)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (red : Equal S s (.con f j c p a) (.data f j p ix))
    (sp : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix)
    (ready : Prepared S R f ms hs names fixed p (p.spineSub blank) C.args a xs)
    (branches : Branches S R f F p ms hs names fixed) :
    Works S R f ms hs names fixed p j ix s (.con (tag f j c) (pack xs)) := by
  obtain ⟨t, get, _, typed, back⟩ := ready.back world found h mem ctor red sp
  refine ⟨typed, ?_⟩
  intro env v call
  have args := ready.typed (Δ := []) rfl (Parameters.above h.params)
  exact back (branches mem ctor ready.lengths.1 get
    (ready.method world found h mem ctor args t) call)

end LambdaP.Full
