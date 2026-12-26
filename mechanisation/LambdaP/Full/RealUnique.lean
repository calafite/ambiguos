/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Staged
import LambdaP.Full.RealLiteral

/-!
# a realised term at an observation type has one runtime value

two runtime values which realise the same closed term at an observation type are equal. the
induction is on the size of the value, as in the readback: the term reduces to one constructor, the
retained fields are the same terms at observation types, and an omitted field leaves no value.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime}

/-- the induction hypothesis at smaller values. -/
def Unique (S : Signature) (R : Runtime) (N : Nat) : Prop :=
  ∀ {A x w w'}, sizeOf w < N → Obs S A → Typed S x A → Real S R A x w → Real S R A x w' →
    w = w'

/-- what is proved at a field tuple of a constructor: a second realisation of the same tuple has
the same runtime tuple. -/
def UniqueClaim (S : Signature) (R : Runtime) (f : Nat) (F : Family) (p : Tm) (C : Ctor)
    (N : Nat) : RealMode → Prop
  | .fields args b s v => ∀ before, C.args = before ++ args →
      Above F p (before.filterMap Arg.ordinary?) b → ObsTrail S f F C before b →
      DataRel S (meaningOf S R) f F p (.fields args b b s s) → sizeOf v ≤ N →
      ∀ v', DataReal S R (meaningOf S R) f F p (.fields args b s v') → v = v'
  | _ => True

variable {f : Nat} {F : Family} {p : Tm} {C : Ctor} {M : Member} {N : Nat}

/-- **two realisations of the fields of a constructor agree.** -/
theorem DataReal.unique (sig : Ordered S) (model : Interprets S S R)
    (found : S.families f = some F) (hM : M ∈ F.members) (hC : C ∈ M.ctors) (out : Unique S R N)
    {mode} (h : DataReal S R (meaningOf S R) f F p mode) : UniqueClaim S R f F p C N mode := by
  have chk := sig.checked.family found
  induction h with
  | value | child | keptArg | droppedArg => trivial
  | done =>
    intro before shape above trail rel hv v' h'
    cases h'
    rfl
  | @kept t rest b x s w v el real tail ih =>
    intro before shape above trail rel hv v' h'
    cases rel with
    | ordinary el' relRest =>
      cases h' with
      | kept el2 real2 tail2 =>
        have form : IsType S (argContext F before) t := by
          cases chk with
          | intro _ _ _ types _ => exact ⟨_, types _ _ (Declared.ordinary hM hC shape)⟩
        have obs : Obs S (t.subst b) := trail.head shape rfl
        have wsz : sizeOf w < N := by simp at hv; omega
        have same := out wsz obs el.1 real real2
        have shape' : C.args = (before ++ [Arg.ordinary true t]) ++ rest := by rw [shape]; simp
        have above' : Above F p ((before ++ [Arg.ordinary true t]).filterMap Arg.ordinary?)
            (Sub.cons x b) := by
          simpa [List.filterMap_append, Arg.ordinary?] using above.cons x t
        have rest' := ih (before ++ [Arg.ordinary true t]) shape' above'
          (trail.ordinary form el.1) relRest (by simp at hv ⊢; omega) _ tail2
        rw [same, rest']
  | @dropped t rest b x s v el tail ih =>
    intro before shape above trail rel hv v' h'
    cases rel with
    | ordinary el' relRest =>
      cases h' with
      | dropped el2 tail2 =>
        have form : IsType S (argContext F before) t := by
          cases chk with
          | intro _ _ _ types _ => exact ⟨_, types _ _ (Declared.ordinary hM hC shape)⟩
        have shape' : C.args = (before ++ [Arg.ordinary false t]) ++ rest := by rw [shape]; simp
        have above' : Above F p ((before ++ [Arg.ordinary false t]).filterMap Arg.ordinary?)
            (Sub.cons x b) := by
          simpa [List.filterMap_append, Arg.ordinary?] using above.cons x t
        exact ih (before ++ [Arg.ordinary false t]) shape' above' (trail.ordinary form el.1)
          relRest hv _ tail2
  | @keptRec tele j indices rest b x s w v fn tail ihfn ihtail =>
    intro before shape above trail rel hv v' h'
    cases rel with
    | recursive childRel typed relRest =>
      have obs := trail.head shape rfl
      cases tele with
      | cons d ds => exact (Obs.not_pi obs sig model).elim
      | nil =>
        cases h' with
        | keptRec fn2 tail2 =>
          cases fn with
          | child dv =>
            cases fn2 with
            | child dv2 =>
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
              have back : ∀ u, DataReal S R (meaningOf S R) f F p
                  (.value j (indices.subst b) x u) →
                  Real S R (.data f j p (indices.subst b)) x u := by
                intro u du
                unfold Real
                rw [Interprets.dataMeaning sig model found hM' dp di]
                exact du
              have real := back _ dv
              have real2 := back _ dv2
              have wsz : sizeOf w < N := by simp at hv; omega
              have same := out wsz obs ty real real2
              have shape' : C.args = (before ++ [Arg.recursive true [] j indices]) ++ rest := by
                rw [shape]; simp
              have above' : Above F p ((before ++ [Arg.recursive true [] j indices]).filterMap
                  Arg.ordinary?) b := by
                simpa [List.filterMap_append, List.filterMap_cons, Arg.ordinary?] using above
              have rest' := ihtail (before ++ [Arg.recursive true [] j indices]) shape' above'
                trail.recursive relRest (by simp at hv ⊢; omega) _ tail2
              rw [same, rest']
  | @droppedRec tele j indices rest b x s v tail ih =>
    intro before shape above trail rel hv v' h'
    cases rel with
    | recursive childRel typed relRest =>
      cases h' with
      | droppedRec tail2 =>
        have shape' : C.args = (before ++ [Arg.recursive false tele j indices]) ++ rest := by
          rw [shape]; simp
        have above' : Above F p ((before ++ [Arg.recursive false tele j indices]).filterMap
            Arg.ordinary?) b := by
          simpa [List.filterMap_append, List.filterMap_cons, Arg.ordinary?] using above
        exact ih (before ++ [Arg.recursive false tele j indices]) shape' above' trail.recursive
          relRest hv _ tail2

/-- **two realisations of a member of a family agree**, given the induction hypothesis at smaller
values. -/
theorem DataReal.uniqueValue (sig : Ordered S) (model : Interprets S S R)
    {j : Nat} {ix x : Tm} (found : S.families f = some F) (mem : F.members[j]? = some M)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (trails : ∀ C ∈ M.ctors, ObsTrail S f F C [] (p.spineSub blank)) (out : Unique S R N)
    {w w' : Val} (hv : sizeOf w ≤ N)
    (real : DataReal S R (meaningOf S R) f F p (.value j ix x w))
    (real' : DataReal S R (meaningOf S R) f F p (.value j ix x w'))
    (rel : DataRel S (meaningOf S R) f F p (.value j ix x x)) : w = w' := by
  cases real with
  | @value _ _ _ c C' M' p₁ a₁ v' mem' ctor' red fields =>
    cases real' with
    | @value _ _ _ c₂ C₂ M₂ p₂ a₂ v₂ mem₂ ctor₂ red₂ fields₂ =>
      cases rel with
      | @value _ _ _ _ c₃ C₃ M₃ p₃ a₃ p₄ a₄ mem₃ ctor₃ ep ep' r₁ r₂ relf sp sp' =>
        have e := Steps.unique S red.1 (by trivial) (by trivial) red₂.1
        cases e
        have e1 := Steps.unique S red.1 (by trivial) (by trivial) r₁.1
        cases e1
        have e2 := Steps.unique S red.1 (by trivial) (by trivial) r₂.1
        cases e2
        rw [mem] at mem' mem₂ mem₃
        cases mem'
        cases mem₂
        cases mem₃
        rw [ctor'] at ctor₂ ctor₃
        cases ctor₂
        cases ctor₃
        have above : Above F p [] (p.spineSub blank) := Parameters.above (model.fields dp)
        have hv' : sizeOf v' ≤ N := by simp at hv; omega
        have hC := List.mem_of_getElem? ctor'
        have same := DataReal.unique sig model found (List.mem_of_getElem? mem) hC out fields []
          (List.nil_append _).symm above (trails _ hC) relf hv' _ fields₂
        rw [same]

/-- one step: values of size at most `N` have a unique realisation at observation types given the
same at smaller sizes. -/
theorem Unique.step (sig : Ordered S) (model : Interprets S S R) (out : Unique S R N)
    {A x : Tm} {w w' : Val} (hw : sizeOf w ≤ N) (obs : Obs S A) (ty : Typed S x A)
    (real : Real S R A x w) (real' : Real S R A x w') : w = w' := by
  rcases obs.head sig with eq | ⟨f, F, j, M, p, ix, found, mem, eq, trails⟩
  · have sorts : Related S R (.sort 0) A .litTy := model.equality eq
    obtain ⟨T, m, n⟩ := sorts.decode
    have eT : meaningOf S R A = litSem S := by
      rw [m.chosen]
      exact n.unique (lit_meaning S R)
    unfold Real at real real'
    rw [eT] at real real'
    obtain ⟨n₁, ru₁, rfl⟩ := real
    obtain ⟨n₂, ru₂, rfl⟩ := real'
    have e := Steps.unique S ru₁.1 (by trivial) (by trivial) ru₂.1
    cases e
    rfl
  · have tyD := (eq.endpoints sig .nil).2.1
    obtain ⟨dp, di⟩ := tyD.dataInv found mem
    have sorts : Related S R (.sort F.level) A (.data f j p ix) := model.equality eq
    obtain ⟨T, m, n⟩ := sorts.decode
    have same : meaningOf S R A = meaningOf S R (.data f j p ix) := by rw [m.chosen, n.chosen]
    have tD : Typed S x (.data f j p ix) := .conv ty eq
    have meaning := Interprets.dataMeaning sig model found mem dp di
    have real₁ : DataReal S R (meaningOf S R) f F p (.value j ix x w) := by
      unfold Real at real
      rw [same, meaning] at real
      exact real
    have real₂ : DataReal S R (meaningOf S R) f F p (.value j ix x w') := by
      unfold Real at real'
      rw [same, meaning] at real'
      exact real'
    have rel : DataRel S (meaningOf S R) f F p (.value j ix x x) := by
      have r := (model.term tD).chosen
      rw [meaning] at r
      exact r.2.2.2
    exact DataReal.uniqueValue sig model found mem dp trails out hw real₁ real₂ rel

/-- the induction hypothesis at every bound. -/
theorem Unique.out (sig : Ordered S) (model : Interprets S S R) (N : Nat) : Unique S R N := by
  induction N with
  | zero => intro A x w w' h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro A x w w' hw obs ty real real'
    exact Unique.step sig model ih (Nat.lt_succ_iff.mp hw) obs ty real real'

/-- **a term at an observation type has one realiser.** -/
theorem Real.unique (sig : Ordered S) (model : Interprets S S R) {A x : Tm} {w w' : Val}
    (obs : Obs S A) (ty : Typed S x A) (real : Real S R A x w) (real' : Real S R A x w') :
    w = w' :=
  Unique.out sig model (sizeOf w + 1) (Nat.lt_succ_self _) obs ty real real'

end LambdaP.Full
