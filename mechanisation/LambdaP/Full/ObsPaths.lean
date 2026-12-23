/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreePaths

/-!
# observation paths at closed instances

the paths of an observation type require only the retained fields to be first order. an omitted
field may have any type. this file repeats the construction of closed first order paths for the
condition of the paper, so that a retained field of a value read back from the runtime is again an
observation type, in the context of the fields already read.
-/

namespace LambdaP.Full

/-- an observation type reached by closing its preceding context: the first order condition on
retained fields only. -/
def Obs (U : Signature) (A : Tm) : Prop :=
  ∃ Γ T σ, Formed U Γ ∧ SubTyped U σ Γ [] ∧ FirstOrderWith U false Γ T ∧ T.subst σ = A

/-- the open paths required of the retained fields of a single constructor. -/
def ObsPaths (U : Signature) (f : Nat) (F : Family) (C : Ctor) (p : Tm) (Γ : Ctx) : Prop :=
  ∀ before a rest, C.args = before ++ a :: rest → a.kept = true →
    FirstOrderWith U false (ordinaryContext p before ++ Γ)
      ((a.type f F.params.length (ordinals before)).subst (fieldBase p before))

/-- the path in a telescope, remembering how the prefix spelling of the parameters and the earlier
ordinary fields were obtained. -/
def ObsTrail (U : Signature) (f : Nat) (F : Family) (C : Ctor) (before : List Arg) (l : Sub) :
    Prop :=
  ∃ Γ p σ, ObsPaths U f F C p Γ ∧ Formed U (ordinaryContext p before ++ Γ) ∧
    SubTyped U σ (ordinaryContext p before ++ Γ) [] ∧
    SubTyped U (fieldBase p before) (argContext F before) (ordinaryContext p before ++ Γ) ∧
    (fun i => (fieldBase p before i).subst σ) = l

variable {U : Signature} {f j : Nat} {F : Family} {C : Ctor} {M : Member}
  {before rest : List Arg} {A x : Tm} {a : Arg} {l : Sub}

/-- an observation type at a closed substitution exposes its head, including the initial path in
every constructor telescope. -/
theorem Obs.head (h : Obs U A) (sig : Ordered U) :
    Equal U A .litTy (.sort 0) ∨
    ∃ f F j M p ix, U.families f = some F ∧ F.members[j]? = some M ∧
      Equal U A (.data f j p ix) (.sort F.level) ∧
      ∀ C ∈ M.ctors, ObsTrail U f F C [] (p.spineSub blank) := by
  obtain ⟨Γ, T, σ, wf, sub, fo, rfl⟩ := h
  rcases fo.step with eq | ⟨f, F, j, M, p, ix, found, mem, eq, paths⟩
  · exact .inl (eq.subst sub)
  refine .inr ⟨f, F, j, M, p.subst σ, ix.subst σ, found, mem, eq.subst sub, ?_⟩
  intro C ctor
  have dp := ((eq.endpoints sig wf).2.1.dataInv found mem).1
  refine ⟨Γ, p, σ, ?_, wf, sub, dp.arguments, ?_⟩
  · intro before a rest shape kept
    exact (paths C ctor before a rest shape).2 kept
  · exact spineSub_subst' σ p dp.isSpine blank

/-- the current retained argument has a closed type which is again an observation type. -/
theorem ObsTrail.head (h : ObsTrail U f F C before l) (shape : C.args = before ++ a :: rest)
    (kept : a.kept = true) :
    Obs U ((a.type f F.params.length (ordinals before)).subst l) := by
  obtain ⟨Γ, p, σ, paths, wf, sub, _, same⟩ := h
  exact ⟨_, _, σ, wf, sub, paths _ _ _ shape kept, by rw [Tm.subst_subst, same]⟩

/-- advance the path by an ordinary field in the prefix. -/
theorem ObsTrail.ordinary {k T} (h : ObsTrail U f F C before l)
    (form : IsType U (argContext F before) T) (ty : Typed U x (T.subst l)) :
    ObsTrail U f F C (before ++ [.ordinary k T]) (Sub.cons x l) := by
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
theorem ObsTrail.recursive {k ds ix} (h : ObsTrail U f F C before l) :
    ObsTrail U f F C (before ++ [.recursive k ds j ix]) l := by
  simpa [ObsTrail, List.filterMap_cons, ordinaryContext, argContext, fieldBase, ordinals,
    Arg.ordinary?] using h

end LambdaP.Full
