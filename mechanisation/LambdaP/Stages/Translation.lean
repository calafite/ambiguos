/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Names

/-!
# translations preserve typing and conversion

a translation sends each constant and each run fact of a signature to a closed term of a pure
signature. it preserves every judgement as soon as three facts hold at the declarations. the image
of a total constant has the translated type and is convertible to the translated body. the image of
a partial constant has the translated type. the image of a run fact proves the translated identity.
this is the induction on judgements used by the lemmas on witnesses and on unrolling and by the
theorem on conservativity.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S : Signature} {κ : Closing}

/-- a closed conversion holds in every context. -/
theorem Judg.equalInContext {Γ : Ctx} {t u A : Tm} (h : Judg S [] (.equal t u A)) :
    Judg S Γ (.equal t u A) := by
  have moved := h.rename (Δ := Γ) (r := fun n => n) (fun _ _ found => by cases found)
  simpa only [Form.rename, Tm.rename_id] using moved

/-- translating the base of an argument list under one more member. -/
theorem base_close (a : Tm) (b : Sub) (binds : Bool) :
    Sub.close κ (if binds then Sub.cons a b else b) =
      if binds then Sub.cons (a.close κ) (b.close κ) else b.close κ := by
  cases binds with
  | true => exact Sub.close_cons _ _
  | false => rfl

/-- a context of fixed types is not changed. -/
theorem closeCtx_fixed {Γ : Ctx} (h : ∀ t ∈ Γ, Fixed κ t) : closeCtx κ Γ = Γ := Fixed.map h

/-- the types on which a declared type depends are fixed, and so is the type. -/
theorem Family.Fixed.declared {F : Family} (h : F.Fixed κ) {Δ : List Tm} {t : Tm}
    (d : Declared F Δ t) : (∀ u ∈ Δ, LambdaP.Full.Fixed κ u) ∧ LambdaP.Full.Fixed κ t := by
  have ordinaries : ∀ {C : Ctor} {before rest : List Arg}, C.Fixed κ → C.args = before ++ rest →
      ∀ u ∈ before.filterMap Arg.ordinary?, LambdaP.Full.Fixed κ u := by
    intro C before rest hC split u hu
    simp only [List.mem_filterMap] at hu
    obtain ⟨a, ha, e⟩ := hu
    have fa := hC.args a (by rw [split]; simp [ha])
    cases a with
    | ordinary k t => cases e; exact fa
    | recursive => cases e
  cases d with
  | index m e =>
    have hM := (h.members _ m).indices
    rw [e] at hM
    exact ⟨fun u hu => hM u (by simp [hu]), hM _ (by simp)⟩
  | ordinary m c e =>
    have hC := (h.members _ m).ctors _ c
    exact ⟨ordinaries hC e,
      hC.args (.ordinary _ _) (e ▸ List.mem_append_right _ List.mem_cons_self)⟩
  | domain m c e split =>
    have hC := (h.members _ m).ctors _ c
    have here := (hC.args (.recursive _ _ _ _) (e ▸ List.mem_append_right _ List.mem_cons_self)).1
    rw [split] at here
    refine ⟨fun u hu => ?_, here _ (by simp)⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact ordinaries hC e u hu
    · simp only [List.mem_map] at hu
      obtain ⟨d, hd, rfl⟩ := hu
      exact here d (by simp [hd])

/-- the indices supplied by a declaration are fixed, and so are their context and member. -/
theorem Family.Fixed.indexUse {F : Family} (h : F.Fixed κ) {Δ : List Tm} {N : Member} {ix : Tm}
    (d : IndexUse F Δ N ix) :
    (∀ u ∈ Δ, LambdaP.Full.Fixed κ u) ∧ N.Fixed κ ∧ LambdaP.Full.Fixed κ ix := by
  have ordinaries : ∀ {C : Ctor} {before rest : List Arg}, C.Fixed κ → C.args = before ++ rest →
      ∀ u ∈ before.filterMap Arg.ordinary?, LambdaP.Full.Fixed κ u := by
    intro C before rest hC split u hu
    simp only [List.mem_filterMap] at hu
    obtain ⟨a, ha, e⟩ := hu
    have fa := hC.args a (by rw [split]; simp [ha])
    cases a with
    | ordinary k t => cases e; exact fa
    | recursive => cases e
  cases d with
  | child m c e found =>
    have hC := (h.members _ m).ctors _ c
    have here := hC.args (.recursive _ _ _ _) (e ▸ List.mem_append_right _ List.mem_cons_self)
    refine ⟨fun u hu => ?_, h.members _ (List.mem_of_getElem? found), here.2⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact ordinaries hC e u hu
    · simp only [List.mem_map] at hu
      obtain ⟨d, hd, rfl⟩ := hu
      exact here.1 d hd
  | result m c =>
    have hC := (h.members _ m).ctors _ c
    exact ⟨ordinaries (rest := []) hC (by simp), h.members _ m, hC.result⟩

/-- the variables of a list of parameters form a list. -/
theorem varSpine_isSpine (n o : Nat) : (varSpine n o).IsSpine := by
  induction n generalizing o with
  | zero => trivial
  | succ n ih => exact ih o

/-- the answer of a primitive at a translated argument list. -/
theorem Primitive.Fixed.lookup {p : Primitive} (h : p.Fixed κ) {a out : Tm}
    (e : p.lookup a = some out) :
    p.lookup (a.close κ) = some out ∧ LambdaP.Full.Fixed κ out := by
  unfold Primitive.lookup at *
  rw [Option.bind_eq_some_iff] at e
  obtain ⟨key, hk, ht⟩ := e
  rw [skeleton_close a key hk]
  exact ⟨ht, h.table key out ht⟩

namespace Stages

open LambdaP.Full.PlainExamples

variable {K : Calculus} {B : Base} {r : Stages} {T : Signature}

/-- **a translation of a signature into a pure signature.** each field is the condition at one kind
of declaration. -/
structure Translates (K : Calculus) (B : Base) (r : Stages) (T : Signature) (κ : Closing) :
    Prop where
  closed : κ.Closed
  families : ∀ {f F}, (load B r).sig.families f = some F → T.families f = some F ∧ F.Fixed κ
  primitives : ∀ {o p}, (load B r).sig.primitives o = some p →
    T.primitives o = some p ∧ p.Fixed κ
  operations : ∀ {g ks}, (load B r).sig.operations g = some ks →
    T.operations g = some ks ∧ κ.name g = .const g
  total : ∀ {g A t}, (load B r).sig.definitions g = some (A, t) →
    Judg T [] (.typed (κ.name g) (A.close κ)) ∧
      Judg T [] (.equal (κ.name g) (t.close κ) (A.close κ))
  partialConst : ∀ {p d}, opaques r p = some d →
    Judg T [] (.typed (κ.name p) (d.type.close κ))
  runFact : ∀ {i earlier b budget}, K.scope r i earlier b budget →
    Judg T [] (.typed (κ.fact i) (.id boolType (b.close κ) truth))

/-- **a translation preserves typing and conversion**, in every context. -/
theorem Translates.judg {Γ : Ctx} {J : Form} (h : Translates K B r T κ)
    (d : Judge K B r Γ J) : Judg T (closeCtx κ Γ) (J.close κ) := by
  have c := h.closed
  induction d <;> simp only [Form.close, Tm.close] at *
  case nil => exact .nil
  case nilEq => exact .nilEq
  case cons e es base _ _ iha ihs =>
    refine .cons (e := e.close κ) ?_ ?_
    · rw [show (e.close κ).type = e.type.close κ from rfl, ← Tm.close_subst c]; exact iha h
    · rw [show (e.close κ).binds = e.binds from rfl, ← base_close]; exact ihs h
  case consEq e es base _ _ iha ihs =>
    refine .consEq (e := e.close κ) ?_ ?_
    · rw [show (e.close κ).type = e.type.close κ from rfl, ← Tm.close_subst c]; exact iha h
    · rw [show (e.close κ).binds = e.binds from rfl, ← base_close]; exact ihs h
  case var found => exact .var (found.close c)
  case sort => exact .sort
  case pi _ _ ihA ihB => exact .pi (ihA h) (ihB h)
  case lam _ _ _ ihA ihB ihb => exact .lam (ihA h) (ihB h) (ihb h)
  case app _ _ ihf iha => rw [Tm.close_inst c]; exact .app (ihf h) (iha h)
  case letE _ _ _ ihA iha ihb => rw [Tm.close_inst c]; exact .letE (ihA h) (iha h) (ihb h)
  case void => exact .void
  case abort _ _ ihA ihe => exact .abort (ihA h) (ihe h)
  case id _ _ _ ihA ihx ihy => exact .id (ihA h) (ihx h) (ihy h)
  case refl _ _ ihA ihx => exact .refl (ihA h) (ihx h)
  case jElim _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.close_shift c] at motive
    exact .jElim (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case litTy => exact .litTy
  case lit => exact .lit
  case prim found args result iha ihr =>
    obtain ⟨found', fixed⟩ := h.primitives found
    have arguments := iha h
    have type := ihr h
    rw [bound_close fixed.args, blank_close] at arguments
    rw [closeCtx_fixed (by simpa using fixed.args), show _ = _ from fixed.result] at type
    rw [instSpine_close c _ _ args.named.1, show _ = _ from fixed.result]
    exact .prim found' arguments type
  case const found cA cb _ _ _ _ => exact (h.total found).1.inContext
  case partialConst found => exact (h.partialConst found).inContext
  case byRun scope _ _ _ _ _ _ => exact (h.runFact scope).inContext
  case data found mem dp _ targets _ small _ _ ihp ihix ihparams ihtypes ihuses =>
    obtain ⟨found', fixed⟩ := h.families found
    have fm := fixed.members _ (List.mem_of_getElem? mem)
    have params := ihp h
    have indices := ihix h
    rw [bound_close fixed.params, blank_close] at params
    rw [bound_close fm.indices, spineSub_close _ dp.named.1, blank_close] at indices
    refine .data found' mem params indices targets ?_ small ?_ ?_
    · intro before t after e
      have out := ihparams before t after e h
      have fp := fixed.params
      rw [e] at fp
      rw [closeCtx_fixed (fun u hu => fp u (by simp at hu; simp [hu])),
        show t.close κ = t from fp t (by simp)] at out
      exact out
    · intro Δ t e
      have out := ihtypes Δ t e h
      obtain ⟨fd, ft⟩ := fixed.declared e
      rw [closeCtx_fixed (fun u hu => by
        simp only [List.mem_append, List.mem_reverse] at hu
        exact hu.elim (fd u) (fixed.params u)), show t.close κ = t from ft] at out
      exact out
    · intro Δ N is e
      have out := ihuses Δ N is e h
      obtain ⟨fd, fn, fi⟩ := fixed.indexUse e
      rw [closeCtx_fixed (fun u hu => by
        simp only [List.mem_append, List.mem_reverse] at hu
        exact hu.elim (fd u) (fixed.params u)), show is.close κ = is from fi,
        bound_close fn.indices, Family.base, spineSub_close _ (varSpine_isSpine _ _),
        varSpine_close, blank_close] at out
      exact out
  case con found mem ctor dp da _ ihp iha ihty =>
    obtain ⟨found', fixed⟩ := h.families found
    have fc := (fixed.members _ (List.mem_of_getElem? mem)).ctors _ (List.mem_of_getElem? ctor)
    have params := ihp h
    have args := iha h
    have type := ihty h
    rw [bound_close fixed.params, blank_close] at params
    rw [entries_close 0 fc.args, spineSub_close _ dp.named.1, blank_close] at args
    simp only [resultIndices_close c fc dp.named.1 da.named.1] at type ⊢
    exact .con found' mem ctor params args type
  case elim found mem motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    obtain ⟨found', fixed⟩ := h.families found
    have fm := fixed.members _ (List.mem_of_getElem? mem)
    have params := ihp h
    have motives := ihms h
    have methods := ihhs h
    have indices := ihix h
    rw [bound_close fixed.params, blank_close] at params
    rw [motiveTele_close c 0 fixed.members, spineSub_close _ dp.named.1, blank_close] at motives
    rw [methodTele_close c fixed, spineSub_close _ dms.named.1, spineSub_close _ dp.named.1,
      blank_close] at methods
    rw [bound_close fm.indices, spineSub_close _ dp.named.1, blank_close] at indices
    rw [apps_close _ dix.named.1]
    exact .elim found' mem (get_close _ _ _ motive) params motives methods indices (ihs h)
  case split found mem motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    obtain ⟨found', fixed⟩ := h.families found
    have fm := fixed.members _ (List.mem_of_getElem? mem)
    have params := ihp h
    have motives := ihms h
    have methods := ihhs h
    have indices := ihix h
    rw [bound_close fixed.params, blank_close] at params
    rw [motiveTele_close c 0 fixed.members, spineSub_close _ dp.named.1, blank_close] at motives
    rw [methodTele_close c fixed, spineSub_close _ dms.named.1, spineSub_close _ dp.named.1,
      blank_close] at methods
    rw [bound_close fm.indices, spineSub_close _ dp.named.1, blank_close] at indices
    rw [apps_close _ dix.named.1]
    exact .split found' mem (get_close _ _ _ motive) params motives methods indices (ihs h)
  case conv _ _ iht ihAB => exact .conv (iht h) (ihAB h)
  case reflexive _ ih => exact .reflexive (ih h)
  case symm _ ih => exact .symm (ih h)
  case trans _ _ ih₁ ih₂ => exact .trans (ih₁ h) (ih₂ h)
  case convEq _ _ iht ihAB => exact .convEq (iht h) (ihAB h)
  case piCong _ _ ihA ihB => exact .piCong (ihA h) (ihB h)
  case lamCong _ _ _ ihA ihB ihb => exact .lamCong (ihA h) (ihB h) (ihb h)
  case appCong _ _ ihf iha => rw [Tm.close_inst c]; exact .appCong (ihf h) (iha h)
  case letCong _ _ _ ihA iha ihb => rw [Tm.close_inst c]; exact .letCong (ihA h) (iha h) (ihb h)
  case abortCong _ _ ihA ihe => exact .abortCong (ihA h) (ihe h)
  case idCong _ _ _ ihA ihx ihy => exact .idCong (ihA h) (ihx h) (ihy h)
  case reflCong _ _ ihA ihx => exact .reflCong (ihA h) (ihx h)
  case jCong _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.close_shift c] at motive
    exact .jCong (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case primCong found args result iha ihr =>
    obtain ⟨found', fixed⟩ := h.primitives found
    have arguments := iha h
    have type := ihr h
    rw [bound_close fixed.args, blank_close] at arguments
    rw [closeCtx_fixed (by simpa using fixed.args), show _ = _ from fixed.result] at type
    rw [instSpine_close c _ _ args.named.1, show _ = _ from fixed.result]
    exact .primCong found' arguments type
  case dataCong found mem dp _ _ ihp ihix ihty =>
    obtain ⟨found', fixed⟩ := h.families found
    have fm := fixed.members _ (List.mem_of_getElem? mem)
    have params := ihp h
    have indices := ihix h
    rw [bound_close fixed.params, blank_close] at params
    rw [bound_close fm.indices, spineSub_close _ dp.named.1, blank_close] at indices
    exact .dataCong found' mem params indices (ihty h)
  case conCong found mem ctor dp da _ ihp iha ihty =>
    obtain ⟨found', fixed⟩ := h.families found
    have fc := (fixed.members _ (List.mem_of_getElem? mem)).ctors _ (List.mem_of_getElem? ctor)
    have params := ihp h
    have args := iha h
    have type := ihty h
    rw [bound_close fixed.params, blank_close] at params
    rw [entries_close 0 fc.args, spineSub_close _ dp.named.1, blank_close] at args
    simp only [resultIndices_close c fc dp.named.1 da.named.1] at type ⊢
    exact .conCong found' mem ctor params args type
  case elimCong found mem motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    obtain ⟨found', fixed⟩ := h.families found
    have fm := fixed.members _ (List.mem_of_getElem? mem)
    have params := ihp h
    have motives := ihms h
    have methods := ihhs h
    have indices := ihix h
    rw [bound_close fixed.params, blank_close] at params
    rw [motiveTele_close c 0 fixed.members, spineSub_close _ dp.named.1, blank_close] at motives
    rw [methodTele_close c fixed, spineSub_close _ dms.named.1, spineSub_close _ dp.named.1,
      blank_close] at methods
    rw [bound_close fm.indices, spineSub_close _ dp.named.1, blank_close] at indices
    rw [apps_close _ dix.named.1]
    exact .elimCong found' mem (get_close _ _ _ motive) params motives methods indices (ihs h)
  case splitCong found mem motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    obtain ⟨found', fixed⟩ := h.families found
    have fm := fixed.members _ (List.mem_of_getElem? mem)
    have params := ihp h
    have motives := ihms h
    have methods := ihhs h
    have indices := ihix h
    rw [bound_close fixed.params, blank_close] at params
    rw [motiveTele_close c 0 fixed.members, spineSub_close _ dp.named.1, blank_close] at motives
    rw [methodTele_close c fixed, spineSub_close _ dms.named.1, spineSub_close _ dp.named.1,
      blank_close] at methods
    rw [bound_close fm.indices, spineSub_close _ dp.named.1, blank_close] at indices
    rw [apps_close _ dix.named.1]
    exact .splitCong found' mem (get_close _ _ _ motive) params motives methods indices (ihs h)
  case beta _ _ _ _ ihA ihB ihb iha =>
    rw [Tm.close_inst c, Tm.close_inst c]
    exact .beta (ihA h) (ihB h) (ihb h) (iha h)
  case zeta _ _ _ ihA iha ihb =>
    rw [Tm.close_inst c, Tm.close_inst c]; exact .zeta (ihA h) (iha h) (ihb h)
  case jRefl _ _ ih₁ ih₂ => exact .jRefl (ih₁ h) (ih₂ h)
  case splitElim _ _ ih₁ ih₂ => exact .splitElim (ih₁ h) (ih₂ h)
  case call found fits _ ih =>
    obtain ⟨found', name⟩ := h.operations found
    have app := ih h
    rw [apps_close _ fits.isSpine, Tm.close, name] at app
    exact .call found' (fits.close κ) app
  case callCong found fits fits' _ ih =>
    obtain ⟨found', name⟩ := h.operations found
    have app := ih h
    rw [apps_close _ fits.isSpine, apps_close _ fits'.isSpine, Tm.close, name] at app
    exact .callCong found' (fits.close κ) (fits'.close κ) app
  case callApps found fits _ ih =>
    obtain ⟨found', name⟩ := h.operations found
    have app := ih h
    rw [apps_close _ fits.isSpine, Tm.close, name] at app ⊢
    exact .callApps found' (fits.close κ) app
  case litCaseBranch branches _ found _ ih₁ ih₂ =>
    refine .litCaseBranch (branches.close κ) (ih₁ h) ?_ (ih₂ h)
    rw [find_close _ branches, found]; rfl
  case litCaseFallback branches _ found _ ih₁ ih₂ =>
    refine .litCaseFallback (branches.close κ) (ih₁ h) ?_ (ih₂ h)
    rw [find_close _ branches, found]; rfl
  case primCompute found entry ca cout spine _ _ _ iha ihr ihout =>
    obtain ⟨found', fixed⟩ := h.primitives found
    obtain ⟨entry', fo⟩ := fixed.lookup entry
    have arguments := iha h
    have type := ihr h
    have out := ihout h
    rw [bound_close fixed.args, blank_close] at arguments
    rw [closeCtx_fixed (by simpa using fixed.args), show _ = _ from fixed.result] at type
    rw [instSpine_close c _ _ spine, show _ = _ from fixed.result, show _ = _ from fo] at out
    rw [instSpine_close c _ _ spine, show _ = _ from fixed.result, show _ = _ from fo]
    exact .primCompute found' entry' (Tm.close_scoped c ca) cout (spine.close κ) arguments type out
  case unfold found _ _ _ _ _ _ => exact (h.total found).2.equalInContext
  case iota found mem ctor method ps as_ _ _ ih₁ ih₂ =>
    obtain ⟨found', fixed⟩ := h.families found
    have fc := (fixed.members _ (List.mem_of_getElem? mem)).ctors _ (List.mem_of_getElem? ctor)
    have two := ih₂ h
    rw [elimReduct_close c fc ps as_] at two ⊢
    exact .iota found' mem ctor (get_close _ _ _ method) (ps.close κ) (as_.close κ) (ih₁ h) two
  case litCase branches _ _ _ _ ihP ihb ihd ihs =>
    refine .litCase (branches.close κ) (ihP h) (fun v body f => ?_) (fun v f => ?_) (ihs h)
    · rw [find_close _ branches, Option.map_eq_some_iff] at f
      obtain ⟨b₀, f₀, rfl⟩ := f
      exact ihb v b₀ f₀ h
    · rw [find_close _ branches, Option.map_eq_none_iff] at f
      exact ihd v f h
  case litCaseCong left right _ same _ _ _ ihP ihb ihd ihs =>
    refine .litCaseCong (left.close κ) (right.close κ) (ihP h) (fun v => ?_)
      (fun v body body' f f' => ?_) (fun v f => ?_) (ihs h)
    · rw [find_close _ left, find_close _ right, Option.isSome_map, Option.isSome_map]
      exact same v
    · rw [find_close _ left, Option.map_eq_some_iff] at f
      rw [find_close _ right, Option.map_eq_some_iff] at f'
      obtain ⟨b₀, f₀, rfl⟩ := f
      obtain ⟨b₁, f₁, rfl⟩ := f'
      exact ihb v b₀ b₁ f₀ f₁ h
    · rw [find_close _ left, Option.map_eq_none_iff] at f
      exact ihd v f h

end Stages

end LambdaP.Full
