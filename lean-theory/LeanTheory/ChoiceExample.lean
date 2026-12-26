/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import Lean4Lean.Theory.Typing.Meta
import LeanTheory.Explicit
import LeanTheory.Necessity

/-!
# an explicit base with choice

one environment with the constants which theorem 2 asks for, and one extension which satisfies all
its hypotheses at once: an opaque proposition with an axiom that it holds. so the theorem is not
empty.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- the constants for truth, existence and choice, the latest first. -/
def choiceConstants : List VConstVal := [
  { name := `Classical.choose_spec, uvars := 1, type := specType },
  { name := `Classical.choose, uvars := 1, type := chooseType },
  { name := `Exists.intro, uvars := 1, type := introType },
  { name := `Exists, uvars := 1, type := existsType },
  { name := `True.intro, uvars := 0, type := .const `True [] },
  { name := `True, uvars := 0, type := .sort .zero }]

/-- the environment has the constants. -/
theorem choice_has : HasChoice (ofList choiceConstants) := by
  constructor <;> simp [ofList, choiceConstants]

/-- the constants are a sequence of inert declarations over the empty environment. -/
theorem choice_extend : Extends ∅ choiceConstants (ofList choiceConstants) := by
  refine ofList_extends (ofList_extends (ofList_extends (ofList_extends (ofList_extends
    (ofList_extends .nil ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  case refine_1 => rfl
  case refine_2 => exact ⟨_, .sort trivial⟩
  case refine_3 => simp [ofList]
  case refine_4 =>
    exact ⟨_, HasType.const (ci := ⟨0, .sort .zero⟩) (by simp [ofList]) nofun rfl⟩
  case refine_5 => simp [ofList]
  case refine_6 => exact ⟨_, by unfold existsType; type_tac⟩
  case refine_7 => simp [ofList]
  case refine_8 =>
    have ex : (ofList (choiceConstants.drop 3)).constants `Exists = some ⟨1, existsType⟩ := by
      simp [ofList, choiceConstants]
    exact ⟨_, by unfold introType; type_tac⟩
  case refine_9 => simp [ofList]
  case refine_10 =>
    have ex : (ofList (choiceConstants.drop 2)).constants `Exists = some ⟨1, existsType⟩ := by
      simp [ofList, choiceConstants]
    exact ⟨_, by unfold chooseType; type_tac⟩
  case refine_11 => simp [ofList]
  case refine_12 =>
    have ex : (ofList (choiceConstants.drop 1)).constants `Exists = some ⟨1, existsType⟩ := by
      simp [ofList, choiceConstants]
    have choose : (ofList (choiceConstants.drop 1)).constants `Classical.choose =
        some ⟨1, chooseType⟩ := by
      simp [ofList, choiceConstants]
    exact ⟨_, by unfold specType; type_tac⟩

/-- the environment is well formed. -/
theorem choice_ordered : (ofList choiceConstants).Ordered := choice_extend.ordered .empty

/-- an opaque proposition and an axiom that it holds, the latest first. -/
def claims : List VConstVal := [
  { name := `evidence, uvars := 0, type := .const `claim [] },
  { name := `claim, uvars := 0, type := .sort .zero }]

/-- the two declarations are well formed over the base. -/
theorem claims_extend :
    Extends (ofList choiceConstants) claims (ofList (claims ++ choiceConstants)) := by
  refine ofList_extends (ofList_extends .nil ?_ ?_) ?_ ?_
  · simp [ofList, choiceConstants]
  · exact ⟨_, .sort trivial⟩
  · simp [ofList, choiceConstants]
  · exact ⟨_, HasType.const (ci := ⟨0, .sort .zero⟩) (by simp [ofList]) nofun rfl⟩

/-- all the hypotheses of theorem 2 hold for this extension, and so does its conclusion: the
proposition is read as `True` and the axiom as its proof. -/
theorem claims_example : (ofList choiceConstants).Ordered ∧ HasChoice (ofList choiceConstants) ∧
    Extends (ofList choiceConstants) claims (ofList (claims ++ choiceConstants)) ∧
    (∀ c ∈ claims, c.uvars = 0) ∧
    Conservative (ofList choiceConstants) (ofList (claims ++ choiceConstants)) 0 ∧
    ∃ s, Interpretation (ofList choiceConstants) claims s := by
  have reading : Interpretation (ofList choiceConstants) claims
      ((Assignment.empty.set `claim (.const `True [])).set `evidence (.const `True.intro [])) := by
    refine .cons (c := ⟨⟨0, .const `claim []⟩, `evidence⟩)
      (.cons (c := ⟨⟨0, .sort .zero⟩, `claim⟩) .nil ?_) ?_
    · exact HasType.const choice_has.truth nofun rfl
    · exact HasType.const choice_has.trivial nofun rfl
  exact ⟨choice_ordered, choice_has, claims_extend, by simp [claims],
    reading.conservative claims_extend choice_ordered 0, _, reading⟩

end LeanTheory
