/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Unrolling

/-!
# booleans and equality in an environment

the constants of Lean for booleans and equality, as hypotheses on an environment, and the few
derivations which the example needs. nothing is asked about their recursors.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- the sort of propositions. -/
abbrev prop : VExpr := .sort .zero

/-- the type of `Eq`, with one universe parameter. -/
def eqType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) prop))

/-- the type of `Eq.refl`, with one universe parameter. -/
def reflType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0)
    (.app (.app (.app (.const `Eq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))

/-- the environment declares booleans and equality at the types which they have in Lean. -/
structure HasBooleans (E : VEnv) : Prop where
  /-- the type of booleans. -/
  bool : E.constants `Bool = some ⟨0, .sort (.succ .zero)⟩
  /-- the boolean `true`. -/
  yes : E.constants `Bool.true = some ⟨0, .const `Bool []⟩
  /-- the boolean `false`. -/
  no : E.constants `Bool.false = some ⟨0, .const `Bool []⟩
  /-- equality. -/
  eq : E.constants `Eq = some ⟨1, eqType⟩
  /-- reflexivity. -/
  refl : E.constants `Eq.refl = some ⟨1, reflType⟩

/-- a larger environment has the same booleans. -/
theorem HasBooleans.mono {E E' : VEnv} (h : HasBooleans E) (le : E ≤ E') : HasBooleans E' :=
  ⟨le.constants h.bool, le.constants h.yes, le.constants h.no, le.constants h.eq,
    le.constants h.refl⟩

section
variable {E : VEnv} (h : HasBooleans E) {U : Nat} {Γ : List VExpr}
include h

/-- the booleans are a type. -/
theorem HasBooleans.bool_typed : E.HasType U Γ (.const `Bool []) (.sort (.succ .zero)) :=
  HasType.const h.bool nofun rfl

/-- `true` is a boolean. -/
theorem HasBooleans.yes_typed : E.HasType U Γ (.const `Bool.true []) (.const `Bool []) :=
  HasType.const h.yes nofun rfl

/-- `false` is a boolean. -/
theorem HasBooleans.no_typed : E.HasType U Γ (.const `Bool.false []) (.const `Bool []) :=
  HasType.const h.no nofun rfl

/-- equal booleans give equal propositions that they are true. -/
theorem HasBooleans.isTrue_congr {b b' : VExpr} (eq : E.IsDefEq U Γ b b' (.const `Bool [])) :
    E.IsDefEq U Γ (isTrue b) (isTrue b') prop :=
  have const : E.HasType U Γ (.const `Eq [.succ .zero])
      (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1) prop))) :=
    HasType.const h.eq (by simp [VLevel.WF]) rfl
  .appDF (B := prop) (.appDF (B := .forallE (.const `Bool []) prop)
    (.appDF const h.bool_typed) eq) h.yes_typed

/-- the translated fact is a proposition. -/
theorem HasBooleans.isTrue_typed {b : VExpr} (typed : E.HasType U Γ b (.const `Bool [])) :
    E.HasType U Γ (isTrue b) prop :=
  h.isTrue_congr typed

/-- a boolean which is equal to `true` by definition is provably true. -/
theorem HasBooleans.isTrue_proof {b : VExpr}
    (eq : E.IsDefEq U Γ b (.const `Bool.true []) (.const `Bool [])) :
    E.HasType U Γ (.app (.app (.const `Eq.refl [.succ .zero]) (.const `Bool []))
      (.const `Bool.true [])) (isTrue b) :=
  have const : E.HasType U Γ (.const `Eq.refl [.succ .zero]) (reflType.instL [.succ .zero]) :=
    HasType.const h.refl (by simp [VLevel.WF]) rfl
  .defeqDF (h.isTrue_congr eq.symm) (HasType.app (HasType.app const h.bool_typed) h.yes_typed)

/-- a translation which keeps the constants of the environment keeps the statement of a fact. -/
theorem HasBooleans.interp_isTrue {s : Assignment}
    (keep : ∀ {c ci}, E.constants c = some ci → s c = none) (b : VExpr) :
    interp s (isTrue b) = isTrue (interp s b) := by
  simp only [isTrue, interp, keep h.eq, keep h.bool, keep h.yes]

end

end LeanTheory
