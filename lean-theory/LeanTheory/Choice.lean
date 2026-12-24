/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Unrolling

/-!
# existence and choice in an environment

the constants of Lean which the converse of theorem 1 uses, as hypotheses on an environment: truth,
the existential quantifier, and the choice function with its property. their definitions in Lean go
through inductive types, and only their types matter here.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- the type of `Exists`. -/
def existsType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) (.sort .zero)) (.sort .zero))

/-- the type of `Exists.intro`. -/
def introType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) (.sort .zero)) (.forallE (.bvar 1)
    (.forallE (.app (.bvar 1) (.bvar 0))
      (.app (.app (.const `Exists [.param 0]) (.bvar 3)) (.bvar 2)))))

/-- the type of `Classical.choose`. in Lean the property under the quantifier is written as an
abstraction, so it is equal to the variable by eta and not literally. -/
def chooseType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) (.sort .zero))
    (.forallE (.app (.app (.const `Exists [.param 0]) (.bvar 1))
      (.lam (.bvar 1) (.app (.bvar 1) (.bvar 0)))) (.bvar 2)))

/-- the type of `Classical.choose_spec`. -/
def specType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) (.sort .zero))
    (.forallE (.app (.app (.const `Exists [.param 0]) (.bvar 1))
      (.lam (.bvar 1) (.app (.bvar 1) (.bvar 0)))) (.app (.bvar 1)
        (.app (.app (.app (.const `Classical.choose [.param 0]) (.bvar 2)) (.bvar 1)) (.bvar 0)))))

/-- the environment declares truth, existence and choice at the types which they have in Lean. -/
structure HasChoice (E : VEnv) : Prop where
  /-- the true proposition. -/
  truth : E.constants `True = some ⟨0, .sort .zero⟩
  /-- its proof. -/
  trivial : E.constants `True.intro = some ⟨0, .const `True []⟩
  /-- the existential quantifier. -/
  ex : E.constants `Exists = some ⟨1, existsType⟩
  /-- a witness proves existence. -/
  intro : E.constants `Exists.intro = some ⟨1, introType⟩
  /-- the choice function on proofs of existence. -/
  choose : E.constants `Classical.choose = some ⟨1, chooseType⟩
  /-- the chosen element has the property. -/
  spec : E.constants `Classical.choose_spec = some ⟨1, specType⟩

/-- a larger environment has the same constants. -/
theorem HasChoice.mono {E E' : VEnv} (h : HasChoice E) (le : E ≤ E') : HasChoice E' :=
  ⟨le.constants h.truth, le.constants h.trivial, le.constants h.ex, le.constants h.intro,
    le.constants h.choose, le.constants h.spec⟩

/-- the statement that some element of a type has a property. -/
def exist (u : VLevel) (A p : VExpr) : VExpr := .app (.app (.const `Exists [u]) A) p

/-- the element which choice gives for a proof of existence. -/
def chosen (u : VLevel) (A p h : VExpr) : VExpr :=
  .app (.app (.app (.const `Classical.choose [u]) A) p) h

/-- the only level of an instance is well formed. -/
theorem single_level {U : Nat} {u : VLevel} (wf : u.WF U) : ∀ l ∈ [u], l.WF U := by
  simpa using wf

/-! ## the constants applied to variables -/

/-- a type variable and a variable for a property of its elements. -/
abbrev propertyCtx (u : VLevel) : List VExpr := [.forallE (.bvar 0) (.sort .zero), .sort u]

section
variable {E : VEnv} (h : HasChoice E) {U : Nat} {u : VLevel} (wf : u.WF U)
include h wf

/-- existence is a proposition. -/
theorem HasChoice.ex_open : E.HasType U (propertyCtx u) (exist u (.bvar 1) (.bvar 0))
    (.sort .zero) :=
  have const : E.HasType U (propertyCtx u) (.const `Exists [u]) (existsType.instL [u]) :=
    HasType.const h.ex (single_level wf) rfl
  have type : E.HasType U (propertyCtx u) (.app (.const `Exists [u]) (.bvar 1))
      (.forallE (.forallE (.bvar 1) (.sort .zero)) (.sort .zero)) :=
    HasType.app const (HasType.bvar (.succ .zero))
  HasType.app type (HasType.bvar .zero)

/-- a proof of existence is also a proof of existence for the property written as an abstraction. -/
theorem HasChoice.expanded_open :
    E.HasType U (exist u (.bvar 1) (.bvar 0) :: propertyCtx u) (.bvar 0)
      (exist u (.bvar 2) (.lam (.bvar 2) (.app (.bvar 2) (.bvar 0)))) :=
  let Γ : List VExpr := exist u (.bvar 1) (.bvar 0) :: propertyCtx u
  have const : E.HasType U Γ (.const `Exists [u]) (existsType.instL [u]) :=
    HasType.const h.ex (single_level wf) rfl
  have type : E.HasType U Γ (.app (.const `Exists [u]) (.bvar 2))
      (.forallE (.forallE (.bvar 2) (.sort .zero)) (.sort .zero)) :=
    HasType.app const (HasType.bvar (.succ (.succ .zero)))
  have property : E.HasType U Γ (.bvar 1) (.forallE (.bvar 2) (.sort .zero)) :=
    HasType.bvar (.succ .zero)
  .defeqDF (.appDF (B := .sort .zero) type (IsDefEq.eta property).symm) (HasType.bvar .zero)

/-- a proof of existence from a witness and a proof of its property. -/
theorem HasChoice.intro_open :
    E.HasType U (.app (.bvar 1) (.bvar 0) :: .bvar 1 :: propertyCtx u)
      (.app (.app (.app (.app (.const `Exists.intro [u]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (exist u (.bvar 3) (.bvar 2)) :=
  let Γ : List VExpr := .app (.bvar 1) (.bvar 0) :: .bvar 1 :: propertyCtx u
  have const : E.HasType U Γ (.const `Exists.intro [u]) (introType.instL [u]) :=
    HasType.const h.intro (single_level wf) rfl
  have type : E.HasType U Γ (.app (.const `Exists.intro [u]) (.bvar 3))
      (.forallE (.forallE (.bvar 3) (.sort .zero)) (.forallE (.bvar 4)
        (.forallE (.app (.bvar 1) (.bvar 0)) (exist u (.bvar 6) (.bvar 2))))) :=
    HasType.app const (HasType.bvar (.succ (.succ (.succ .zero))))
  have property : E.HasType U Γ (.app (.app (.const `Exists.intro [u]) (.bvar 3)) (.bvar 2))
      (.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0)) (exist u (.bvar 5) (.bvar 4)))) :=
    HasType.app type (HasType.bvar (.succ (.succ .zero)))
  have witness : E.HasType U Γ
      (.app (.app (.app (.const `Exists.intro [u]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.forallE (.app (.bvar 2) (.bvar 1)) (exist u (.bvar 4) (.bvar 3))) :=
    HasType.app property (HasType.bvar (.succ .zero))
  HasType.app witness (HasType.bvar .zero)

/-- the chosen element has the type. -/
theorem HasChoice.choose_open :
    E.HasType U (exist u (.bvar 1) (.bvar 0) :: propertyCtx u)
      (chosen u (.bvar 2) (.bvar 1) (.bvar 0)) (.bvar 2) :=
  let Γ : List VExpr := exist u (.bvar 1) (.bvar 0) :: propertyCtx u
  have const : E.HasType U Γ (.const `Classical.choose [u]) (chooseType.instL [u]) :=
    HasType.const h.choose (single_level wf) rfl
  have type : E.HasType U Γ (.app (.const `Classical.choose [u]) (.bvar 2))
      (.forallE (.forallE (.bvar 2) (.sort .zero))
        (.forallE (exist u (.bvar 3) (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0)))) (.bvar 4))) :=
    HasType.app const (HasType.bvar (.succ (.succ .zero)))
  have property : E.HasType U Γ (.app (.app (.const `Classical.choose [u]) (.bvar 2)) (.bvar 1))
      (.forallE (exist u (.bvar 2) (.lam (.bvar 2) (.app (.bvar 2) (.bvar 0)))) (.bvar 3)) :=
    HasType.app type (HasType.bvar (.succ .zero))
  HasType.app property (h.expanded_open wf)

/-- the chosen element has the property. -/
theorem HasChoice.spec_open :
    E.HasType U (exist u (.bvar 1) (.bvar 0) :: propertyCtx u)
      (.app (.app (.app (.const `Classical.choose_spec [u]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (.bvar 1) (chosen u (.bvar 2) (.bvar 1) (.bvar 0))) :=
  let Γ : List VExpr := exist u (.bvar 1) (.bvar 0) :: propertyCtx u
  have const : E.HasType U Γ (.const `Classical.choose_spec [u]) (specType.instL [u]) :=
    HasType.const h.spec (single_level wf) rfl
  have type : E.HasType U Γ (.app (.const `Classical.choose_spec [u]) (.bvar 2))
      (.forallE (.forallE (.bvar 2) (.sort .zero))
        (.forallE (exist u (.bvar 3) (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0))))
          (.app (.bvar 1) (chosen u (.bvar 4) (.bvar 1) (.bvar 0))))) :=
    HasType.app const (HasType.bvar (.succ (.succ .zero)))
  have property : E.HasType U Γ
      (.app (.app (.const `Classical.choose_spec [u]) (.bvar 2)) (.bvar 1))
      (.forallE (exist u (.bvar 2) (.lam (.bvar 2) (.app (.bvar 2) (.bvar 0))))
        (.app (.bvar 2) (chosen u (.bvar 3) (.bvar 2) (.bvar 0)))) :=
    HasType.app type (HasType.bvar (.succ .zero))
  HasType.app property (h.expanded_open wf)

/-! ## the constants applied to closed terms -/

variable (ord : E.Ordered) {A p : VExpr} (type : E.HasType U [] A (.sort u))
  (property : E.HasType U [] p (.forallE A (.sort .zero)))
include type property

omit h in
/-- a closed type and a closed property are a substitution for the two variables. -/
theorem property_subst : Ctx.SubstEq E U [] (values [p, A]) (values [p, A]) (propertyCtx u) :=
  .cons (.cons .nil (.sort wf) type)
    (.forallE (u := u) (v := .succ .zero) (HasType.bvar .zero) (.sort trivial)) property

include ord

/-- existence over a closed type is a proposition. -/
theorem HasChoice.ex_closed : E.HasType U [] (exist u A p) (.sort .zero) :=
  IsDefEq.subst ord (property_subst wf type property) (h.ex_open wf)

/-- a closed witness with the property proves existence. -/
theorem HasChoice.intro_closed {w q : VExpr} (witness : E.HasType U [] w A)
    (proof : E.HasType U [] q (.app p w)) : ∃ r, E.HasType U [] r (exist u A p) := by
  have σ : Ctx.SubstEq E U [] (values [q, w, p, A]) (values [q, w, p, A])
      (.app (.bvar 1) (.bvar 0) :: .bvar 1 :: propertyCtx u) :=
    .cons (.cons (property_subst wf type property) (HasType.bvar (.succ .zero)) witness)
      (HasType.app (B := .sort .zero) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)) proof
  exact ⟨_, IsDefEq.subst ord σ (h.intro_open wf)⟩

omit ord in
/-- a closed proof of existence extends the substitution. -/
theorem exist_subst {q : VExpr} (proof : E.HasType U [] q (exist u A p)) :
    Ctx.SubstEq E U [] (values [q, p, A]) (values [q, p, A])
      (exist u (.bvar 1) (.bvar 0) :: propertyCtx u) :=
  .cons (property_subst wf type property) (h.ex_open wf) proof

/-- the chosen element is a closed term of the type. -/
theorem HasChoice.choose_closed {q : VExpr} (proof : E.HasType U [] q (exist u A p)) :
    E.HasType U [] (chosen u A p q) A :=
  IsDefEq.subst ord (exist_subst h wf type property proof) (h.choose_open wf)

/-- the chosen element has the property. -/
theorem HasChoice.spec_closed {q : VExpr} (proof : E.HasType U [] q (exist u A p)) :
    ∃ r, E.HasType U [] r (.app p (chosen u A p q)) :=
  ⟨_, IsDefEq.subst ord (exist_subst h wf type property proof) (h.spec_open wf)⟩

end

end LeanTheory
