/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Realisation

/-!
# first order paths at closed prefix instances
-/

namespace LambdaP.Full

/-- a first order type reached by closing its preceding context. -/
def Focus (U : Signature) (A : Tm) : Prop :=
  ∃ Γ T σ, Formed U Γ ∧ SubTyped U σ Γ [] ∧ FirstOrder U Γ T ∧ T.subst σ = A

/-- the substitution used to instantiate a field in its preceding context. -/
def fieldBase (p : Tm) (before : List Arg) :=
  Sub.upN (ordinals before) (p.spineSub blank)

/-- the open paths required of the fields of a single constructor. -/
def Paths (U : Signature) (f : Nat) (F : Family) (C : Ctor) (p : Tm) (Γ : Ctx) : Prop :=
  ∀ before a rest, C.args = before ++ a :: rest → a.kept = true ∧
    FirstOrder U (ordinaryContext p before ++ Γ)
      ((a.type f F.params.length (ordinals before)).subst (fieldBase p before))

/-- the path in a telescope, remembering how the prefix spelling of the
parameters and earlier ordinary fields were obtained. -/
def Trail (U : Signature) (f : Nat) (F : Family) (C : Ctor) (before : List Arg) (l : Sub) : Prop :=
  ∃ Γ p σ, Paths U f F C p Γ ∧ Formed U (ordinaryContext p before ++ Γ) ∧
    SubTyped U σ (ordinaryContext p before ++ Γ) [] ∧
    SubTyped U (fieldBase p before) (argContext F before) (ordinaryContext p before ++ Γ) ∧
    (fun i => (fieldBase p before i).subst σ) = l

variable {U : Signature} {f j : Nat} {F : Family} {C : Ctor} {M : Member}
  {before rest : List Arg} {A x : Tm} {a : Arg} {l : Sub}

/-- a first order path at a closed substitution exposes its prefix type,
including the initial path in every constructor telescope. -/
theorem Focus.head (h : Focus U A) (sig : Ordered U) :
    Equal U A .litTy (.sort 0) ∨
    ∃ f F j M p ix, U.families f = some F ∧ F.members[j]? = some M ∧
      Equal U A (.data f j p ix) (.sort F.level) ∧
      ∀ C ∈ M.ctors, Trail U f F C [] (p.spineSub blank) := by
  obtain ⟨Γ, T, σ, wf, sub, fo, rfl⟩ := h
  rcases fo.step with eq | ⟨f, F, j, M, p, ix, found, mem, eq, paths⟩
  · exact .inl (eq.subst sub)
  refine .inr ⟨f, F, j, M, p.subst σ, ix.subst σ, found, mem, eq.subst sub, ?_⟩
  intro C ctor
  have dp := ((eq.endpoints sig wf).2.1.dataInv found mem).1
  refine ⟨Γ, p, σ, ?_, wf, sub, dp.arguments, ?_⟩
  · intro before a rest shape
    obtain ⟨kept, next⟩ := paths C ctor before a rest shape
    exact ⟨kept rfl, next (kept rfl)⟩
  · exact spineSub_subst' σ p dp.isSpine blank

/-- the current argument is retained and its closed type is again first order. -/
theorem Trail.head (h : Trail U f F C before l) (shape : C.args = before ++ a :: rest) :
    a.kept = true ∧ Focus U ((a.type f F.params.length (ordinals before)).subst l) := by
  obtain ⟨Γ, p, σ, paths, wf, sub, _, same⟩ := h
  obtain ⟨kept, fo⟩ := paths _ _ _ shape
  exact ⟨kept, _, _, σ, wf, sub, fo, by rw [Tm.subst_subst, same]⟩

/-- extending the ordinary context instantiates the new field under the old ones. -/
theorem ordinary_snoc (p : Tm) (before : List Arg) (k : Bool) (T : Tm) :
    ordinaryContext p (before ++ [.ordinary k T]) =
      T.subst (fieldBase p before) :: ordinaryContext p before := by
  have aux (ds : List (Bool × Tm)) (n : Nat) :
      substTele (p.spineSub blank) n (ds ++ [(true,T)]) =
        substTele (p.spineSub blank) n ds ++
          [(true, T.subst (Sub.upN (n + ds.length) (p.spineSub blank)))] := by
    induction ds generalizing n with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨k, A⟩ := d
      simp only [List.cons_append, substTele, ih (n+1), List.length_cons]
      rw [show n + 1 + ds.length = n + (ds.length + 1) by omega]
  simp [ordinaryContext, Arg.ordinary?, aux, fieldBase, ordinals]

/-- advance the path by an ordinary field in the prefix. -/
theorem Trail.ordinary {k T} (h : Trail U f F C before l)
    (form : IsType U (argContext F before) T) (ty : Typed U x (T.subst l)) :
    Trail U f F C (before ++ [.ordinary k T]) (Sub.cons x l) := by
  obtain ⟨Γ, p, σ, paths, wf, sub, lifted, same⟩ := h
  have fb : fieldBase p (before ++ [.ordinary k T]) = (fieldBase p before).up := by
    simp [fieldBase, ordinals_snoc, Arg.isOrdinary, Sub.upN]
  have ctx : argContext F (before ++ [.ordinary k T]) = T :: argContext F before := by
    simp [argContext, Arg.ordinary?]
  obtain ⟨i, d⟩ := form
  refine ⟨Γ, p, Sub.cons x σ, paths, ?_⟩
  rw [ordinary_snoc, List.cons_append, fb, ctx]
  refine ⟨.cons wf (d.subst lifted), sub.cons ?_, lifted.up T, ?_⟩
  · rwa [Tm.subst_subst, same]
  · funext i
    cases i with
    | zero => rfl
    | succ i => exact (Tm.shift_subst_cons _ _ _).trans (congrFun same i)

/-- a recursive argument does not bind an ordinary variable. -/
theorem Trail.recursive {k ds ix} (h : Trail U f F C before l) :
    Trail U f F C (before ++ [.recursive k ds j ix]) l := by
  simpa [Trail, List.filterMap_cons, ordinaryContext, argContext, fieldBase, ordinals, Arg.ordinary?] using h

end LambdaP.Full
