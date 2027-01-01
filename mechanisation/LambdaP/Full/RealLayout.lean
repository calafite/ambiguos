/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PlainReadback

/-!
# realisers under a layout of retained variables
-/

namespace LambdaP.Full

/-- the runtime value passes the test of the chosen meaning. -/
def Real (S : Signature) (R : Runtime) (A t : Tm) (v : Val) : Prop :=
  (meaningOf S R A).real t v

/-- a runtime environment extended by fresh values at the front. -/
inductive Extra (env : Val) : Nat → Val → Prop where
  | nil : Extra env 0 env
  | cons {n tail} (v) : Extra env n tail → Extra env (n + 1) (.pair v tail)

/-- code at each layout slot supplies a realiser under every later extension.
a discarded slot has no code and therefore no runtime test. -/
def Supplies (S : Signature) (R : Runtime) (Γ : Ctx) (σ : Sub) (ρ : Layout) (env : Val) : Prop :=
  ∀ {i A}, Lookup Γ i A → ∀ {n tail e}, Extra env n tail → ρ i n = some e →
    Realises R tail e (Real S R (A.subst σ) (σ i))

/-- successful runs of the code of an open term at a closing substitution.
the source signature determines the erasure, the ambient one the interpretation. -/
def RealTerm (U S : Signature) (R : Runtime) (Γ : Ctx) (t A : Tm) : Prop :=
  ∀ {σ ρ env e}, SubTyped S σ Γ [] → Supplies S R Γ σ ρ env →
    eraseWith U totalName ρ .term t = some e → Realises R env e (Real S R (A.subst σ) (t.subst σ))

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {σ : Sub} {ρ : Layout}
  {env v w : Val} {A B x y : Tm} {i n : Nat}

/-- extensions compose in the order of the new binders. -/
theorem Extra.append {u m} (h : Extra env n v) (k : Extra v m u) : Extra env (n + m) u := by
  induction k with
  | nil => exact h
  | cons x _ ih => exact .cons x ih

/-- an old lookup is shifted past the new binders. -/
theorem Extra.look {tail} (h : Extra env n tail) (i : Nat) : tail.look (i + n) = env.look i := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- variable zero of a retained binder and the shifted older slots. -/
theorem Supplies.keep (h : Supplies S R Γ σ ρ env) (r : Real S R (A.subst σ) x v) :
    Supplies S R (A :: Γ) (Sub.cons x σ) (ρ.push true) (.pair v env) := by
  intro i B found n tail e fresh slot
  cases found with
  | here =>
    rw [Tm.shift_subst_cons]
    change some (Expr.var n) = some e at slot
    cases slot
    intro _ _ value run
    cases run with
    | var get =>
      have same := fresh.look 0
      rw [Nat.zero_add] at same
      rw [same, Val.look] at get
      cases get
      exact r
  | there older =>
    rw [Tm.shift_subst_cons]
    have more := (Extra.cons v (.nil (env := env))).append fresh
    rw [Nat.add_comm] at more
    exact h older more slot

/-- a dropped binder adds only the kernel term. -/
theorem Supplies.drop (h : Supplies S R Γ σ ρ env) (x A : Tm) :
    Supplies S R (A :: Γ) (Sub.cons x σ) (ρ.push false) env := by
  intro i B found n tail e fresh slot
  cases found with
  | here => cases slot
  | there older =>
    rw [Tm.shift_subst_cons]
    exact h older fresh slot

/-- a realiser is unchanged by semantic conversion of its type. -/
theorem Real.cast (h : Real S R A x v) (eq : Related S R (.sort i) A B) : Real S R B x v := by
  unfold Real
  rw [eq.meanings.2.chosen]
  exact h

/-- realisers of the two endpoints of a semantic equality coincide. -/
theorem Real.move (h : Real S R A x v) (eq : Related S R A x y) : Real S R A y v := by
  obtain ⟨_, _, m, e⟩ := eq
  unfold Real at *
  rw [m.chosen] at h ⊢
  exact m.per.real e.2.2.2 h

/-- typed conversion of the term in an interpreted signature. -/
theorem Real.equal (h : Real S R A x v) (model : Interprets S S R) (eq : Equal S x y A) :
    Real S R A y v := h.move (model.equality eq)

/-- typed conversion of the carrier in an interpreted signature. -/
theorem Real.convert (h : Real S R A x v) (model : Interprets S S R)
    (eq : Equal S A B (.sort i)) : Real S R B x v := h.cast (model.equality eq)

/-- variables use the layout at depth zero. -/
theorem RealTerm.var (h : Lookup Γ i A) : RealTerm U S R Γ (.var i) A := by
  intro _ _ _ _ _ supply er
  exact supply h .nil er

/-- closed realisation is the empty instance of the layout theorem. -/
theorem RealTerm.closed {e} (h : RealTerm U S R [] x A) (er : erase U x = some e) :
    Realises R .nil e (Real S R A x) := by
  have r := h (σ := Tm.var) (ρ := .openVars) (env := .nil) .empty
    (fun v => by cases v) er
  simpa only [Tm.subst_var] using r

/-- a realiser at a literal type fixes the value and the kernel literal. -/
theorem Real.literal (h : Real S R .litTy x v) :
    ∃ n, v = .lit n ∧ Reduces S x (.lit n) .litTy := by
  unfold Real at h
  rw [(lit_meaning S R).chosen] at h
  obtain ⟨n, r, e⟩ := h
  exact ⟨n, e, r⟩

/-- the unit returned by an erased type former realises its code. -/
theorem Real.universe (i : Nat) (x : Tm) (v : Val) : Real S R (.sort i) x v := by
  unfold Real
  rw [(sort_meaning S R i).chosen, universeSem]
  trivial

end LambdaP.Full
