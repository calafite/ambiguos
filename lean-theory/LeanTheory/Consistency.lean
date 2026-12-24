/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Explicit

/-!
# the explicit base is as consistent as the theory with no constants

a boolean is read as a proposition, `true` and `false` as the true and the false proposition of
second order logic, and equality as Leibniz equality. each constant of the explicit base gets a
closed term of its translated type over the empty environment, so theorem 1 applies. a proof of
`false = true` becomes a proof of `∀ P : Prop, P`.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- the false proposition of second order logic: every proposition holds. -/
def bot : VExpr := .forallE prop (.bvar 0)

/-- the true proposition of second order logic: every proposition implies itself. -/
def top : VExpr := .forallE prop (.forallE (.bvar 0) (.bvar 1))

/-- two terms have the same properties. the variables are the second term, the first term and
their type. -/
def same : VExpr :=
  .forallE (.forallE (.bvar 2) prop) (.forallE (.app (.bvar 0) (.bvar 2)) (.app (.bvar 1) (.bvar 2)))

/-- Leibniz equality on the types of a universe. -/
def leibniz (u : VLevel) : VExpr := .lam (.sort u) (.lam (.bvar 0) (.lam (.bvar 1) same))

/-- the proof that Leibniz equality is reflexive. -/
def leibnizRefl (u : VLevel) : VExpr :=
  .lam (.sort u) (.lam (.bvar 0) (.lam (.forallE (.bvar 1) prop)
    (.lam (.app (.bvar 0) (.bvar 1)) (.bvar 0))))

section
variable {E : VEnv} {U : Nat} {Γ : List VExpr}

/-- the false proposition is a proposition. -/
theorem bot_typed : E.HasType U Γ bot prop :=
  prop_forall (u := .succ .zero) trivial (.sort trivial) (HasType.bvar .zero)

/-- the true proposition is a proposition. -/
theorem top_typed : E.HasType U Γ top prop :=
  prop_forall (u := .succ .zero) trivial (.sort trivial)
    (prop_forall (u := .zero) trivial (HasType.bvar .zero) (HasType.bvar (.succ .zero)))

variable {u : VLevel} (wf : u.WF U)
include wf

/-- having the same properties is a proposition. -/
theorem same_typed : E.HasType U (.bvar 1 :: .bvar 0 :: .sort u :: Γ) same prop := by
  have predicate : E.HasType U (.bvar 1 :: .bvar 0 :: .sort u :: Γ) (.forallE (.bvar 2) prop)
      (.sort (.imax u (.succ .zero))) :=
    .forallE (HasType.bvar (.succ (.succ .zero))) (.sort trivial)
  refine prop_forall (u := .imax u (.succ .zero)) ⟨wf, trivial⟩ predicate (prop_forall (u := .zero) trivial ?_ ?_)
  · exact HasType.app (B := prop) (HasType.bvar .zero) (HasType.bvar (.succ (.succ .zero)))
  · exact HasType.app (B := prop) (HasType.bvar (.succ .zero)) (HasType.bvar (.succ (.succ .zero)))

/-- Leibniz equality has the type of equality. -/
theorem leibniz_typed : E.HasType U Γ (leibniz u)
    (.forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1) prop))) :=
  .lam (.sort wf) (.lam (HasType.bvar .zero) (.lam (HasType.bvar (.succ .zero)) (same_typed wf)))

/-- Leibniz equality between two terms computes to the statement that they have the same properties.
the types of the terms are written as substitution produces them. -/
theorem leibniz_app (ord : E.Ordered) {A a b : VExpr} (type : E.HasType U Γ A (.sort u))
    (left : E.HasType U Γ a ((VExpr.bvar 0).inst A))
    (right : E.HasType U Γ b (((VExpr.bvar 1).inst A 1).inst a)) :
    E.IsDefEq U Γ (.app (.app (.app (leibniz u) A) a) b)
      (((same.inst A 2).inst a 1).inst b) prop := by
  have inner : E.HasType U (.bvar 0 :: .sort u :: Γ) (.lam (.bvar 1) same)
      (.forallE (.bvar 1) prop) := .lam (HasType.bvar (.succ .zero)) (same_typed wf)
  have first := IsDefEq.beta (HasType.lam (HasType.bvar .zero) inner) type
  have second := IsDefEq.beta (HasType.instN ord (.succ .zero) inner type) left
  have third := IsDefEq.beta (HasType.instN ord (.succ .zero)
    (HasType.instN ord (.succ (.succ .zero)) (same_typed wf) type) left) right
  exact (IsDefEq.appDF (.appDF first left) right).trans ((IsDefEq.appDF second right).trans third)

/-- the proof of reflexivity has the type of `Eq.refl`. -/
theorem leibnizRefl_typed (ord : E.Ordered) : E.HasType U Γ (leibnizRefl u)
    (.forallE (.sort u) (.forallE (.bvar 0)
      (.app (.app (.app (leibniz u) (.bvar 1)) (.bvar 0)) (.bvar 0)))) := by
  refine .lam (.sort wf) (.lam (HasType.bvar .zero) ?_)
  have type : E.HasType U (.bvar 0 :: .sort u :: Γ) (.bvar 1) (.sort u) :=
    HasType.bvar (.succ .zero)
  have term : E.HasType U (.bvar 0 :: .sort u :: Γ) (.bvar 0) (.bvar 1) := HasType.bvar .zero
  refine .defeqDF (leibniz_app wf ord type term term).symm ?_
  refine HasType.lam (.forallE type (.sort trivial)) (.lam (u := .zero) ?_ (HasType.bvar .zero))
  exact HasType.app (B := prop) (HasType.bvar .zero) (HasType.bvar (.succ .zero))

end

/-- the reading of booleans as propositions, with Leibniz equality. -/
def reading : Assignment :=
  ((((Assignment.empty.set `Bool prop).set `Bool.true top).set `Bool.false bot).set `Eq
    (leibniz (.param 0))).set `Eq.refl (leibnizRefl (.param 0))

/-- the reading is an interpretation of the constants in the empty environment. -/
theorem reading_interprets : Interpretation ∅ booleanConstants reading := by
  have level : (VLevel.param 0).WF 1 := by decide
  refine .cons (c := ⟨⟨1, reflType⟩, `Eq.refl⟩) (.cons (c := ⟨⟨1, eqType⟩, `Eq⟩)
    (.cons (c := ⟨⟨0, .const `Bool []⟩, `Bool.false⟩)
    (.cons (c := ⟨⟨0, .const `Bool []⟩, `Bool.true⟩)
    (.cons (c := ⟨⟨0, .sort (.succ .zero)⟩, `Bool⟩) .nil ?_) ?_) ?_) ?_) ?_
  · exact .sort trivial
  · exact top_typed
  · exact bot_typed
  · exact leibniz_typed level
  · exact leibnizRefl_typed level .empty

/-- if the two propositions were equal, the false one would have a proof: apply the equality to the
property of implying the false proposition. -/
theorem collapse {E : VEnv} (ord : E.Ordered) {p : VExpr}
    (proof : E.HasType 0 [] p (.app (.app (.app (leibniz (.succ .zero)) prop) bot) top)) :
    ∃ q, E.HasType 0 [] q bot := by
  have refutes : E.HasType 0 [prop] (.forallE (.bvar 0) bot) prop :=
    prop_forall (u := .zero) trivial (HasType.bvar .zero) bot_typed
  have property : E.HasType 0 [] (.lam prop (.forallE (.bvar 0) bot)) (.forallE prop prop) :=
    .lam (.sort trivial) refutes
  have all := IsDefEq.defeqDF (leibniz_app (u := .succ .zero) trivial ord (.sort trivial)
    bot_typed top_typed) proof
  have start : E.HasType 0 [] (.lam bot (.bvar 0)) (.app (.lam prop (.forallE (.bvar 0) bot)) bot) :=
    .defeqDF (IsDefEq.beta refutes bot_typed).symm (HasType.lam bot_typed (HasType.bvar .zero))
  have finish : E.HasType 0 [] _ (.forallE top bot) :=
    .defeqDF (IsDefEq.beta refutes top_typed) (HasType.app (HasType.app all property) start)
  have truth : E.HasType 0 [] (.lam prop (.lam (.bvar 0) (.bvar 0))) top :=
    .lam (.sort trivial) (.lam (u := .zero) (HasType.bvar .zero) (HasType.bvar .zero))
  exact ⟨_, HasType.app finish truth⟩

/-- **a proof of `false = true` over the explicit base gives a proof of `∀ P : Prop, P` with no
constants**. -/
theorem booleans_consistent (consistent : ¬ ∃ q, (∅ : VEnv).HasType 0 [] q bot) :
    ¬ ∃ p, (ofList booleanConstants).HasType 0 [] p (isTrue (.const `Bool.false [])) :=
  fun ⟨_, proof⟩ => consistent (collapse .empty
    ((reading_interprets.translation booleans_extend .empty).isDefEq .empty proof))

/-- the example after theorem 3 over the explicit base. the only hypothesis is that the judgement of
Lean4Lean with no constants and no equations does not prove every proposition. -/
theorem Dependency.explicit (consistent : ¬ ∃ q, (∅ : VEnv).HasType 0 [] q bot) :
    Adequate (ofList booleanConstants) (accepts `answer `first) (signature `answer `first `second) ∧
      accepts `answer `first (discarding `answer `first) 0 ∧
      ∀ k, (∃ s, Unrolled (ofList booleanConstants) k (signature `answer `first `second) s) ↔
        1 ≤ k :=
  depth_covers_dependencies booleans_has
    (by constructor <;> simp [ofList, booleanConstants]) booleans_ordered
    (booleans_consistent consistent)

end LeanTheory
