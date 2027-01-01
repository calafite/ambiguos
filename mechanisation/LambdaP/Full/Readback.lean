/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.ObsPaths
import LambdaP.Full.PlainReadback
import LambdaP.Full.Shapes

/-!
# reading a runtime value back at any observation type

a runtime value which realises a closed term at an observation type is the retained tree of a
typed constructor tree convertible to the term. this holds for families with parameters, indices,
omitted fields and mutual members, in any signature with a model. the induction is on the size of
the value: a retained ordinary field and a direct recursive child are smaller values at observation
types, and an omitted field is kept as the term it already is.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime}

/-- an omitted field leaves no trace in the erasure of a tuple. -/
theorem erase_fields_skip {a rest : Tm} {ks : List Bool} :
    eraseWith S totalName Layout.openVars (.fields (false :: ks)) (.cons a rest) =
      eraseWith S totalName Layout.openVars (.fields ks) rest := by
  simp [eraseWith]

/-- a recursive field without binders has the type of a member at the same parameters. -/
theorem childType_nil {f j : Nat} {p ix : Tm} (σ : Sub) :
    childType f p [] j ix σ = .data f j p (ix.subst σ) := by
  simp only [childType, substTele, pis, List.length_nil, Nat.add_zero, Tm.rename_id, Sub.upN]

/-- the chosen meaning of a member at typed parameters and indices is the relation of its family. -/
theorem Interprets.dataMeaning (sig : Ordered S) (model : Interprets S S R) {f F j M p ix}
    (found : S.families f = some F) (mem : F.members[j]? = some M)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (di : Judg S [] (.fields ix (bound M.indices) (p.spineSub blank))) :
    meaningOf S R (.data f j p ix) = dataSem S R (meaningOf S R) f F p j ix := by
  obtain ⟨d⟩ := (sig.checked.family found).presentation (Extends.refl S) model found
  exact (d.meaning mem (model.fields dp) (model.fields di)).chosen

/-- a product is never an observation type. -/
theorem Obs.not_pi {k A B} (h : Obs S (.pi k A B)) (sig : Ordered S) (model : Interprets S S R) :
    False := by
  rcases h.head sig with eq | ⟨_, _, _, _, _, _, _, _, eq, _⟩
  · exact (model.equality eq).pi_not_lit
  · exact (model.equality eq).pi_not_data

/-- the induction hypothesis at smaller values: retained fields of smaller size are read back. -/
def Out (S : Signature) (R : Runtime) (N : Nat) : Prop :=
  ∀ {A x w}, sizeOf w < N → Obs S A → Typed S x A → Real S R A x w →
    ∃ T, CtorTree S none T ∧ Typed S T A ∧ Equal S x T A ∧ retainedTree S T = some w

/-- what is proved at a field tuple of a constructor: the retained fields are replaced by their
trees and the omitted fields are kept, the new tuple is equal to the old one over the base, the
result is a constructor tree, and its erasure has the value of the runtime tuple. -/
def FieldsClaim (S : Signature) (R : Runtime) (f : Nat) (F : Family) (p : Tm) (C : Ctor)
    (N : Nat) : RealMode → Prop
  | .fields args b s v => ∀ before, C.args = before ++ args →
      Above F p (before.filterMap Arg.ordinary?) b → ObsTrail S f F C before b →
      DataRel S (meaningOf S R) f F p (.fields args b b s s) → sizeOf v ≤ N →
      ∃ us, CtorTree S (some (args.map Arg.kept)) us ∧
        Sides S [] s us (entries f F.params.length (ordinals before) args) b ∧
        Judg S [] (.fieldsEqual s us (entries f F.params.length (ordinals before) args) b) ∧
        ∃ e, eraseWith S totalName Layout.openVars (.fields (args.map Arg.kept)) us = some e ∧
          e.toVal = some v
  | _ => True

variable {f : Nat} {F : Family} {p : Tm} {C : Ctor} {M : Member} {N : Nat}

/-- **the fields of a constructor are read back** by induction on the realisation of the tuple. -/
theorem DataReal.read (sig : Ordered S) (model : Interprets S S R)
    (found : S.families f = some F) (hM : M ∈ F.members) (hC : C ∈ M.ctors) (out : Out S R N)
    {mode} (h : DataReal S R (meaningOf S R) f F p mode) : FieldsClaim S R f F p C N mode := by
  have chk := sig.checked.family found
  induction h with
  | value | child | keptArg | droppedArg => trivial
  | done =>
    intro before shape above trail rel hv
    exact ⟨.nil, .nil, .nil, .nilEq, .nil, by simp [eraseWith], rfl⟩
  | @kept t rest b x s w v el real tail ih =>
    intro before shape above trail rel hv
    cases rel with
    | ordinary el' relRest =>
      have form : IsType S (argContext F before) t := by
        cases chk with
        | intro _ _ _ types _ => exact ⟨_, types _ _ (Declared.ordinary hM hC shape)⟩
      have obs : Obs S (t.subst b) := trail.head shape rfl
      have wsz : sizeOf w < N := by simp at hv; omega
      obtain ⟨T, cT, tT, eT, rT⟩ := out wsz obs el.1 real
      have shape' : C.args = (before ++ [Arg.ordinary true t]) ++ rest := by rw [shape]; simp
      have above' : Above F p ((before ++ [Arg.ordinary true t]).filterMap Arg.ordinary?)
          (Sub.cons x b) := by
        simpa [List.filterMap_append, Arg.ordinary?] using above.cons x t
      have hord : ordinals (before ++ [Arg.ordinary true t]) = ordinals before + 1 := by
        simp [ordinals_snoc, Arg.isOrdinary]
      obtain ⟨us, cs, sides, eqs, e, he, hw⟩ := ih (before ++ [Arg.ordinary true t]) shape' above'
        (trail.ordinary form el.1) relRest (by simp at hv ⊢; omega)
      rw [hord] at sides eqs
      obtain ⟨e₁, h₁, hw₁⟩ := retainedTree_eq rT
      refine ⟨.cons T us, .keep cT cs, ?_, ?_, .pair e₁ e, erase_fields_cons h₁ he, ?_⟩
      · exact Sides.cons (e := ⟨true, t, true⟩) eT el.1 tT sides
      · exact .consEq (e := ⟨true, t, true⟩) eT eqs
      · simp [Expr.toVal, hw₁, hw]
  | @dropped t rest b x s v el tail ih =>
    intro before shape above trail rel hv
    cases rel with
    | ordinary el' relRest =>
      have form : IsType S (argContext F before) t := by
        cases chk with
        | intro _ _ _ types _ => exact ⟨_, types _ _ (Declared.ordinary hM hC shape)⟩
      have shape' : C.args = (before ++ [Arg.ordinary false t]) ++ rest := by rw [shape]; simp
      have above' : Above F p ((before ++ [Arg.ordinary false t]).filterMap Arg.ordinary?)
          (Sub.cons x b) := by
        simpa [List.filterMap_append, Arg.ordinary?] using above.cons x t
      have hord : ordinals (before ++ [Arg.ordinary false t]) = ordinals before + 1 := by
        simp [ordinals_snoc, Arg.isOrdinary]
      obtain ⟨us, cs, sides, eqs, e, he, hw⟩ := ih (before ++ [Arg.ordinary false t]) shape' above'
        (trail.ordinary form el.1) relRest hv
      rw [hord] at sides eqs
      refine ⟨.cons x us, .skip cs, ?_, ?_, e, (erase_fields_skip.trans he), hw⟩
      · exact Sides.cons (e := ⟨false, t, true⟩) (.reflexive el.1) el.1 el.1 sides
      · exact .consEq (e := ⟨false, t, true⟩) (.reflexive el.1) eqs
  | @keptRec tele j indices rest b x s w v fn tail ihfn ihtail =>
    intro before shape above trail rel hv
    cases rel with
    | recursive childRel typed relRest =>
      have obs := trail.head shape rfl
      cases tele with
      | cons d ds => exact (Obs.not_pi obs sig model).elim
      | nil =>
        cases fn with
        | child dv =>
          have ety : ((Arg.recursive true [] j indices).type f F.params.length
              (ordinals before)).subst b = .data f j p (indices.subst b) := by
            rw [show ordinals before = (before.filterMap Arg.ordinary?).length from rfl,
              above.child f true [] j indices, childType_nil]
          rw [ety] at obs
          have ty : Typed S x (.data f j p (indices.subst b)) := by
            have := typed.1
            rwa [childType_nil] at this
          obtain ⟨i, tyD⟩ := ty.regular sig .nil
          obtain ⟨G, M', hG, hM'⟩ := tyD.dataHead
          rw [found] at hG
          cases hG
          obtain ⟨dp, di⟩ := tyD.dataInv found hM'
          have real : Real S R (.data f j p (indices.subst b)) x w := by
            unfold Real
            rw [Interprets.dataMeaning sig model found hM' dp di]
            exact dv
          have wsz : sizeOf w < N := by simp at hv; omega
          obtain ⟨T, cT, tT, eT, rT⟩ := out wsz obs ty real
          have shape' : C.args = (before ++ [Arg.recursive true [] j indices]) ++ rest := by
            rw [shape]; simp
          have above' : Above F p ((before ++ [Arg.recursive true [] j indices]).filterMap
              Arg.ordinary?) b := by
            simpa [List.filterMap_append, List.filterMap_cons, Arg.ordinary?] using above
          have hord : ordinals (before ++ [Arg.recursive true [] j indices]) = ordinals before := by
            simp [ordinals_snoc, Arg.isOrdinary]
          obtain ⟨us, cs, sides, eqs, e, he, hw⟩ := ihtail (before ++ [Arg.recursive true [] j indices])
            shape' above' trail.recursive relRest (by simp at hv ⊢; omega)
          rw [hord] at sides eqs
          obtain ⟨e₁, h₁, hw₁⟩ := retainedTree_eq rT
          refine ⟨.cons T us, .keep cT cs, ?_, ?_, .pair e₁ e, erase_fields_cons h₁ he, ?_⟩
          · refine Sides.cons (e := ⟨true, _, false⟩) ?_ ?_ ?_ sides
            · simpa only [ety] using eT
            · simpa only [ety] using ty
            · simpa only [ety] using tT
          · refine .consEq (e := ⟨true, _, false⟩) ?_ eqs
            simpa only [ety] using eT
          · simp [Expr.toVal, hw₁, hw]
  | @droppedRec tele j indices rest b x s v tail ih =>
    intro before shape above trail rel hv
    cases rel with
    | recursive childRel typed relRest =>
      have ety : ((Arg.recursive false tele j indices).type f F.params.length
          (ordinals before)).subst b = childType f p tele j indices b := by
        rw [show ordinals before = (before.filterMap Arg.ordinary?).length from rfl,
          above.child f false tele j indices]
      have shape' : C.args = (before ++ [Arg.recursive false tele j indices]) ++ rest := by
        rw [shape]; simp
      have above' : Above F p ((before ++ [Arg.recursive false tele j indices]).filterMap
          Arg.ordinary?) b := by
        simpa [List.filterMap_append, List.filterMap_cons, Arg.ordinary?] using above
      have hord : ordinals (before ++ [Arg.recursive false tele j indices]) = ordinals before := by
        simp [ordinals_snoc, Arg.isOrdinary]
      obtain ⟨us, cs, sides, eqs, e, he, hw⟩ := ih (before ++ [Arg.recursive false tele j indices])
        shape' above' trail.recursive relRest hv
      rw [hord] at sides eqs
      refine ⟨.cons x us, .skip cs, ?_, ?_, e, (erase_fields_skip.trans he), hw⟩
      · refine Sides.cons (e := ⟨false, _, false⟩) ?_ ?_ ?_ sides
        · simpa only [ety] using Judg.reflexive typed.1
        · simpa only [ety] using typed.1
        · simpa only [ety] using typed.1
      · refine .consEq (e := ⟨false, _, false⟩) ?_ eqs
        simpa only [ety] using Judg.reflexive typed.1

/-- **a realised member of a family is read back**, given the induction hypothesis at smaller
values. the parameters of the constructor are kept as they are, the retained fields are replaced
by their trees and the indices are converted at the end. -/
theorem DataReal.readValue (sig : Ordered S) (model : Interprets S S R)
    {j : Nat} {ix x : Tm} (found : S.families f = some F) (mem : F.members[j]? = some M)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (trails : ∀ C ∈ M.ctors, ObsTrail S f F C [] (p.spineSub blank)) (out : Out S R N)
    {w : Val} (hv : sizeOf w ≤ N)
    (real : DataReal S R (meaningOf S R) f F p (.value j ix x w))
    (rel : DataRel S (meaningOf S R) f F p (.value j ix x x)) :
    ∃ T, CtorTree S none T ∧ Typed S T (.data f j p ix) ∧ Equal S x T (.data f j p ix) ∧
      retainedTree S T = some w := by
  have chk := sig.checked.family found
  cases real with
  | @value _ _ _ c C' M' p₁ a₁ v' mem' ctor' red fields =>
    cases rel with
    | @value _ _ _ _ c₂ C₂ M₂ p₁ a₂ p₃ a₃ mem₂ ctor₂ ep ep' r₁ r₂ relf sp sp' =>
      have e := red.unique r₁ trivial trivial
      cases e
      have e' := red.unique r₂ trivial trivial
      cases e'
      rw [mem] at mem' mem₂
      cases mem'
      cases mem₂
      rw [ctor'] at ctor₂
      cases ctor₂
      have above : Above F p [] (p.spineSub blank) := Parameters.above (model.fields dp)
      have hv' : sizeOf v' ≤ N := by simp at hv; omega
      have hC := List.mem_of_getElem? ctor'
      obtain ⟨us, cs, sides, eqs, e, he, hw⟩ := DataReal.read sig model found
        (List.mem_of_getElem? mem) hC out fields [] (List.nil_append _).symm above
        (trails _ hC) relf hv'
      have h0 : ordinals [] = 0 := rfl
      rw [h0] at sides eqs
      obtain ⟨l, r, tele⟩ := sp
      have hix := tele.fieldsEqual
      have idx := chk.result_fields mem ctor' dp sides.1
      have ty := chk.form found mem dp idx
      have eT : Equal S (.data f j p (resultIndices f F C' p a₁)) (.data f j p ix)
          (.sort F.level) := .dataCong found mem dp.fields_refl hix ty
      have params : Sides S [] p p₁ (bound F.params) blank := ep.presupposition sig.checked .nil
      have right := chk.con_right found mem ctor' ep eqs ty params sides
      have e2 := Judg.conCong found mem ctor' ep sides.1.fields_refl ty
      have e3 := Judg.conCong found mem ctor' ep eqs ty
      refine ⟨.con f j c p₁ us, .con found mem ctor' cs, .conv right eT, ?_, ?_⟩
      · exact .trans red.2.2 (.trans (.convEq (.symm e2) eT) (.convEq e3 eT))
      · simp [retainedTree, erase_con found mem ctor' he, Expr.toVal, hw]

/-- the literal case of the readback: a realised term at the literal type is a literal. -/
theorem Readback.literal (model : Interprets S S R) {A x : Tm} {w : Val}
    (eq : Equal S A .litTy (.sort 0)) (real : Real S R A x w) :
    ∃ T, CtorTree S none T ∧ Typed S T A ∧ Equal S x T A ∧ retainedTree S T = some w := by
  have sorts : Related S R (.sort 0) A .litTy := model.equality eq
  obtain ⟨T, m, n⟩ := sorts.decode
  have eT : meaningOf S R A = litSem S := by
    rw [m.chosen]
    exact n.unique (lit_meaning S R)
  unfold Real at real
  rw [eT] at real
  obtain ⟨n, ru, rfl⟩ := real
  exact ⟨.lit n, .lit, .conv .lit (.symm eq), .convEq ru.2.2 (.symm eq), rfl⟩

/-- **one step of the readback**: values of size at most `N` are read back at observation types
given the same at smaller sizes. -/
theorem Readback.step (sig : Ordered S) (model : Interprets S S R) (out : Out S R N)
    {A x : Tm} {w : Val} (hw : sizeOf w ≤ N) (obs : Obs S A) (ty : Typed S x A)
    (real : Real S R A x w) :
    ∃ T, CtorTree S none T ∧ Typed S T A ∧ Equal S x T A ∧ retainedTree S T = some w := by
  rcases obs.head sig with eq | ⟨f, F, j, M, p, ix, found, mem, eq, trails⟩
  · exact Readback.literal model eq real
  · have tyD := (eq.endpoints sig .nil).2.1
    obtain ⟨dp, di⟩ := tyD.dataInv found mem
    have sorts : Related S R (.sort F.level) A (.data f j p ix) := model.equality eq
    obtain ⟨T, m, n⟩ := sorts.decode
    have same : meaningOf S R A = meaningOf S R (.data f j p ix) := by rw [m.chosen, n.chosen]
    have tD : Typed S x (.data f j p ix) := .conv ty eq
    have meaning := Interprets.dataMeaning sig model found mem dp di
    have real' : DataReal S R (meaningOf S R) f F p (.value j ix x w) := by
      unfold Real at real
      rw [same, meaning] at real
      exact real
    have rel : DataRel S (meaningOf S R) f F p (.value j ix x x) := by
      have r := (model.term tD).chosen
      rw [meaning] at r
      exact r.2.2.2
    obtain ⟨T', cT, tT, eT, rT⟩ := DataReal.readValue sig model found mem dp trails out hw real' rel
    exact ⟨T', cT, .conv tT (.symm eq), .convEq eT (.symm eq), rT⟩

/-- the induction hypothesis at every bound. -/
theorem Readback.out (sig : Ordered S) (model : Interprets S S R) (N : Nat) : Out S R N := by
  induction N with
  | zero => intro A x w h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro A x w hw obs ty real
    exact Readback.step sig model ih (Nat.lt_succ_iff.mp hw) obs ty real

/-- **readback at observation types.** in a signature with a model, a runtime value which
realises a closed term at an observation type is the retained tree of a typed constructor tree
convertible to the term. the family may have parameters, indices, omitted fields and mutual
members. -/
theorem Interprets.readback (sig : Ordered S) (model : Interprets S S R) {A x : Tm} {w : Val}
    (obs : Obs S A) (ty : Typed S x A) (real : Real S R A x w) :
    ∃ T, CtorTree S none T ∧ Typed S T A ∧ Equal S x T A ∧ retainedTree S T = some w :=
  Readback.out sig model (sizeOf w + 1) (Nat.lt_succ_self _) obs ty real

end LambdaP.Full
