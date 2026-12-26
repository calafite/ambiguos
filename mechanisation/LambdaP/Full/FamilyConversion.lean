/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Methods

/-!
# dependent conversion for constructors and eliminators
-/

namespace LambdaP.Full

variable {S : Signature} {F : Family} {Γ : Ctx} {M : Member} {C : Ctor}
  {f j c l : Nat} {p p' a a' ms ms' hs hs' ix ix' s s' m : Tm}

/-- typing of a closed telescope instance gives the corresponding substitution. -/
theorem Judg.arguments {ts} (d : Judg S Γ (.fields a (bound ts) blank)) :
    SubTyped S (a.spineSub blank) ts.reverse Γ := by
  simpa using d.bound_sub SubTyped.empty

/-- equal arguments give equal substitutions. -/
theorem Judg.argumentsEq {ts} (d : Judg S Γ (.fieldsEqual a a' (bound ts) blank)) :
    SubEqual S (a.spineSub blank) (a'.spineSub blank) ts.reverse Γ := by
  simpa using d.bound_subEq (SubEqual.empty (τ := blank))

/-- the parameters start just after the ordinary arguments. -/
theorem Judg.field_tail {args n m b}
    (d : Judg S Γ (.fields a (entries f n m args) b)) (i : Nat) :
    fieldSub (entries f n m args) a b (ordinals args + i) = b i := by
  induction args generalizing a m b i with
  | nil => simp [ordinals, entries, fieldSub]
  | cons t ts ih =>
      cases d with
      | cons x rest =>
          cases t with
          | ordinary k A =>
              have eq : ordinals (.ordinary k A :: ts) = ordinals ts + 1 := by
                simp [ordinals, Arg.ordinary?]
              rw [eq, show ordinals ts + 1 + i = ordinals ts + (i + 1) by omega]
              exact ih rest (i + 1)
          | recursive => exact ih rest i

/-- the parameter part of the substitution for the constructor result. -/
theorem Judg.result_base
    (dp : Judg S Γ (.fields p (bound F.params) blank))
    (da : Judg S Γ (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank))) :
    (fun i => (F.base (C.args.filterMap Arg.ordinary?) i).subst
      (fieldSub (entries f F.params.length 0 C.args) a (p.spineSub blank))) =
      p.spineSub blank := by
  let σ := fieldSub (entries f F.params.length 0 C.args) a (p.spineSub blank)
  have vars : ∀ n, (varSpine n (ordinals C.args)).subst σ =
      (varSpine n 0).subst (p.spineSub blank) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [varSpine, varSpine, Tm.subst, Tm.subst, Tm.subst, Tm.subst, Nat.zero_add, ih]
        exact congrArg (fun t => Tm.cons t _) (da.field_tail n)
  have eq := vars F.params.length
  rw [← dp.bound_length, Tm.spine_vars dp.isSpine] at eq
  unfold Family.base
  rw [spineSub_subst' _ _ (vars_spine _ _)]
  change ((varSpine F.params.length (ordinals C.args)).subst σ).spineSub blank = _
  rw [← dp.bound_length, eq]

/-- substituting the actual fields types the constructor indices. -/
theorem Family.Checked.result_fields (check : Family.Checked S F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg S Γ (.fields p (bound F.params) blank))
    (da : Judg S Γ (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank))) :
    Judg S Γ (.fields (resultIndices f F C p a) (bound M.indices) (p.spineSub blank)) := by
  cases check with
  | intro _ _ _ _ uses =>
      have sub := da.fields_sub dp.arguments
      rw [endCtx_entries] at sub
      have out := (uses _ _ _ (.result (List.mem_of_getElem? mem)
        (List.mem_of_getElem? ctor))).subst sub
      simp only [Form.subst, Judg.result_base dp da] at out
      exact out

/-- functionality of the indices for equal parameters and field spines. -/
theorem Family.Checked.result_equal (check : Family.Checked S F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg S Γ (.fields p (bound F.params) blank))
    (da : Judg S Γ (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank)))
    (ep : Judg S Γ (.fieldsEqual p p' (bound F.params) blank))
    (ea : Judg S Γ (.fieldsEqual a a' (entries f F.params.length 0 C.args) (p.spineSub blank))) :
    Judg S Γ (.fieldsEqual (resultIndices f F C p a) (resultIndices f F C p' a')
      (bound M.indices) (p.spineSub blank)) := by
  cases check with
  | intro _ _ _ _ uses =>
      have sub := da.fields_sub dp.arguments
      have equal := ea.fields_subEq ep.argumentsEq
      rw [endCtx_entries] at sub equal
      have out := (uses _ _ _ (.result (List.mem_of_getElem? mem)
        (List.mem_of_getElem? ctor))).functional sub equal
      simp only [Functional, Judg.result_base dp da] at out
      exact out

/-- the second constructor has the first constructor's type. -/
theorem Family.Checked.con_right (check : Family.Checked S F)
    (found : S.families f = some F) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (ep : Judg S Γ (.fieldsEqual p p' (bound F.params) blank))
    (ea : Judg S Γ (.fieldsEqual a a' (entries f F.params.length 0 C.args) (p.spineSub blank)))
    (ty : Judg S Γ (.typed (.data f j p (resultIndices f F C p a)) (.sort F.level)))
    (params : Sides S Γ p p' (bound F.params) blank)
    (fields : Sides S Γ a a' (entries f F.params.length 0 C.args) (p.spineSub blank)) :
    Judg S Γ (.typed (.con f j c p' a') (.data f j p (resultIndices f F C p a))) := by
  have dp := params.2 (τ := blank) check.params .empty .empty
  have da := fields.2 (check.fields found (List.mem_of_getElem? mem)
    (List.mem_of_getElem? ctor)) params.1.arguments ep.argumentsEq
  have idx := check.result_fields mem ctor dp da
  have eq := check.result_equal mem ctor params.1 fields.1 ep ea
  exact .conv (.con found mem ctor dp da (check.form found mem dp idx))
    (.symm (.dataCong found mem ep eq ty))

/-- the second eliminator is typed at the original motive application. -/
theorem Family.Checked.elim_right (check : Family.Checked S F)
    (found : S.families f = some F) (mem : F.members[j]? = some M) (get : ms.get j = some m)
    (ep : Judg S Γ (.fieldsEqual p p' (bound F.params) blank))
    (em : Judg S Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (ei : Judg S Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)))
    (es : Judg S Γ (.equal s s' (.data f j p ix)))
    (params : Sides S Γ p p' (bound F.params) blank)
    (motives : Sides S Γ ms ms' (motiveTele f F l 0 F.members) (p.spineSub blank))
    (methods : Sides S Γ hs hs' (methodTele f F) (ms.spineSub (p.spineSub blank)))
    (indices : Sides S Γ ix ix' (bound M.indices) (p.spineSub blank))
    (major : Judg S Γ (.typed s' (.data f j p ix))) :
    Judg S Γ (.typed (.elim f j p' ms' hs' ix' s') (.app true (apps m [] ix) s)) ∧
      Judg S Γ (.typed (.split f j p' ms' hs' ix' s') (.app true (apps m [] ix) s)) := by
  have dp := params.2 (τ := blank) check.params .empty .empty
  have dm := motives.2 (check.motives found l) params.1.arguments ep.argumentsEq
  have dh := methods.2 (check.methods found l) (motives.1.motive_sub params.1.arguments rfl)
    (em.motive_subEq ep.argumentsEq)
  have di := indices.2 (check.indices (List.mem_of_getElem? mem)) params.1.arguments ep.argumentsEq
  have ds := Judg.conv major (.dataCong found mem ep ei (check.form found mem params.1 indices.1))
  obtain ⟨m', get', eq⟩ := em.select_motive mem get
  have atIndex := eq.indices_congr ei
  rw [motive_major params.1 indices.1] at atIndex
  have e := Judg.symm (.appCong (B := .sort l) atIndex es)
  exact ⟨.conv (.elim found mem get' dp dm dh di ds) e, .conv (.split found mem get' dp dm dh di ds) e⟩

end LambdaP.Full
