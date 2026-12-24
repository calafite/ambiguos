/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Dependency

/-!
# an explicit base with booleans and equality

the example after theorem 3 asks for a consistent base with booleans and equality. this file gives one
environment with these constants, and shows that it is well formed. a closed proof of
`false = true` in it gives a closed proof of `∀ P : Prop, P` with no constants at all: the
booleans are read as propositions and equality as Leibniz equality. this reading is an interpretation of
inert declarations, so it is an application of theorem 1.

nothing here proves that the judgement with no constants is consistent. this is the one hypothesis
of the example which stays open.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-! ## environments from a list -/

/-- the environment of a list of constants, with no equations. -/
def ofList (cs : List VConstVal) : VEnv where
  constants n := (cs.find? fun c => decide (c.name = n)).map (·.toVConstant)
  defeqs _ := False

/-- one more constant with a new name and a well-formed type. -/
theorem ofList_extends {E : VEnv} {Δ cs : List VConstVal} {c : VConstVal}
    (h : Extends E Δ (ofList cs)) (new : (ofList cs).constants c.name = none)
    (wf : c.toVConstant.WF (ofList cs)) : Extends E (c :: Δ) (ofList (c :: cs)) := by
  refine .cons h wf ?_
  simp only [addConst, new, Option.some.injEq]
  refine VEnv.ext ?_ rfl
  funext n
  simp only [ofList, List.find?_cons]
  by_cases same : c.name = n <;> simp [same]

/-- a product into the propositions is a proposition. -/
theorem prop_forall {E : VEnv} {U : Nat} {Γ : List VExpr} {A B : VExpr} {u : VLevel}
    (wf : u.WF U) (domain : E.HasType U Γ A (.sort u)) (body : E.HasType U (A :: Γ) B prop) :
    E.HasType U Γ (.forallE A B) prop :=
  .defeqDF (.sortDF (l := .imax u .zero) ⟨wf, trivial⟩ trivial VLevel.imax_zero) (.forallEDF domain body)

/-! ## the environment -/

/-- the constants for booleans and equality, the latest first. -/
def booleanConstants : List VConstVal := [
  { name := `Eq.refl, uvars := 1, type := reflType },
  { name := `Eq, uvars := 1, type := eqType },
  { name := `Bool.false, uvars := 0, type := .const `Bool [] },
  { name := `Bool.true, uvars := 0, type := .const `Bool [] },
  { name := `Bool, uvars := 0, type := .sort (.succ .zero) }]

/-- the environment has the constants. -/
theorem booleans_has : HasBooleans (ofList booleanConstants) := by
  constructor <;> simp [ofList, booleanConstants]

/-- the constants are a sequence of inert declarations over the empty environment. -/
theorem booleans_extend : Extends ∅ booleanConstants (ofList booleanConstants) := by
  refine ofList_extends (ofList_extends (ofList_extends (ofList_extends (ofList_extends
    .nil ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  case refine_1 => rfl
  case refine_2 => exact ⟨_, .sort trivial⟩
  case refine_3 => simp [ofList]
  case refine_4 =>
    exact ⟨_, HasType.const (ci := ⟨0, .sort (.succ .zero)⟩) (by simp [ofList]) nofun rfl⟩
  case refine_5 => simp [ofList]
  case refine_6 =>
    exact ⟨_, HasType.const (ci := ⟨0, .sort (.succ .zero)⟩) (by simp [ofList]) nofun rfl⟩
  case refine_7 => simp [ofList]
  case refine_8 =>
    exact ⟨_, .forallE (.sort (by decide)) (.forallE (.bvar .zero)
      (.forallE (.bvar (.succ .zero)) (.sort trivial)))⟩
  case refine_9 => simp [ofList]
  case refine_10 =>
    let two : List VExpr := [.bvar 0, .sort (.param 0)]
    have eq : (ofList (booleanConstants.drop 1)).HasType 1 two (.const `Eq [.param 0]) eqType :=
      HasType.const (ci := ⟨1, eqType⟩) (by simp [ofList, booleanConstants]) (by decide) rfl
    have type : (ofList (booleanConstants.drop 1)).HasType 1 two (.app (.const `Eq [.param 0])
        (.bvar 1)) (.forallE (.bvar 1) (.forallE (.bvar 2) prop)) :=
      HasType.app eq (HasType.bvar (.succ .zero))
    have side : (ofList (booleanConstants.drop 1)).HasType 1 two (.app (.app
        (.const `Eq [.param 0]) (.bvar 1)) (.bvar 0)) (.forallE (.bvar 1) prop) :=
      HasType.app type (HasType.bvar .zero)
    exact ⟨_, .forallE (.sort (by decide)) (.forallE (HasType.bvar .zero)
      (HasType.app side (HasType.bvar .zero)))⟩

/-- the environment is well formed. -/
theorem booleans_ordered : (ofList booleanConstants).Ordered := booleans_extend.ordered .empty

end LeanTheory
