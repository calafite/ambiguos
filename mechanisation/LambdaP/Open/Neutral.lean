/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Interpretation

/-!
# blocked terms

weak head reduction of an open term can stop at a term which waits for a variable, or at the call
of a table which waits for its arguments. such terms are called neutral, and a term
which reduces to one is called blocked. a blocked term never reaches a value, and every
elimination of a blocked term is blocked.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature}

/-- a term which is not a value and takes no weak head step. -/
def Neutral (S : Signature) (t : Tm) : Prop := ¬ t.IsValue ∧ ∀ u, ¬ Red S .step t u

/-- a term whose reduction ends at a neutral term. -/
def Blocked (S : Signature) (t : Tm) : Prop := ∃ n, Steps S t n ∧ Neutral S n

/-- a neutral term is blocked. -/
theorem Neutral.blocked {t : Tm} (h : Neutral S t) : Blocked S t := ⟨t, .refl t, h⟩

/-- expansion of a blocked term. -/
theorem Blocked.expand {t u : Tm} (h : Blocked S u) (r : Steps S t u) : Blocked S t :=
  h.imp fun _ e => ⟨r.trans e.1, e.2⟩

/-- two reductions of one term can be compared when the second ends at a term without a step. -/
theorem Steps.toEnd {t u v : Tm} (first : Steps S t u) (stop : ∀ w, ¬ Red S .step v w) :
    Steps S t v → Steps S u v := by
  induction first with
  | refl => exact id
  | step h _ ih =>
    intro second
    cases second with
    | refl => exact (stop _ h).elim
    | step h' rest => exact ih (h.deterministic S h' ▸ rest)

/-- a value takes no step. -/
theorem value_stops {v : Tm} (h : v.IsValue) : ∀ w, ¬ Red S .step v w := fun _ r => Red.value S r rfl h

/-- **a blocked term does not reach a value.** -/
theorem Blocked.no_value {t v : Tm} (h : Blocked S t) (r : Steps S t v) (value : v.IsValue) :
    False := by
  obtain ⟨n, s, nv, halt⟩ := h
  have back := Steps.toEnd r halt s
  cases back with
  | refl => exact nv value
  | step one _ => exact value_stops value _ one

/-- an elimination of a blocked term is blocked when its context lifts reduction and stops at
neutral terms. -/
theorem Blocked.lift {t : Tm} (E : Tm → Tm) (h : Blocked S t)
    (step : ∀ u v, Red S .step u v → Red S .step (E u) (E v))
    (stop : ∀ n, Neutral S n → Neutral S (E n)) : Blocked S (E t) := by
  obtain ⟨n, r, end_⟩ := h
  have lift : ∀ u v, Steps S u v → Steps S (E u) (E v) := by
    intro u v s
    induction s with
    | refl => exact .refl _
    | step one _ ih => exact .step (step _ _ one) ih
  exact ⟨_, lift _ _ r, stop _ end_⟩

/-- an application of a blocked function is blocked. -/
theorem Blocked.app {f : Tm} (h : Blocked S f) (k : Bool) (a : Tm) : Blocked S (.app k f a) := by
  refine h.lift (fun f => .app k f a) (fun _ _ => .appFun) fun n e => ⟨id, fun u r => ?_⟩
  cases r with
  | beta => exact e.1 trivial
  | appFun r => exact e.2 _ r

/-- elimination of a blocked identity proof. -/
theorem Blocked.jElim {q : Tm} (h : Blocked S q) (A x P d y : Tm) :
    Blocked S (.jElim A x P d y q) := by
  refine h.lift (fun q => .jElim A x P d y q) (fun _ _ => .jProof) fun n e => ⟨id, fun u r => ?_⟩
  cases r with
  | jRefl => exact e.1 trivial
  | jProof r => exact e.2 _ r

/-- a literal case with a blocked scrutinee. -/
theorem Blocked.litCase {s : Tm} (h : Blocked S s) (P bs d : Tm) :
    Blocked S (.litCase P bs d s) := by
  refine h.lift (fun s => .litCase P bs d s) (fun _ _ => .litScrutinee)
    fun n e => ⟨id, fun u r => ?_⟩
  cases r with
  | litBranch => exact e.1 trivial
  | litFallback => exact e.1 trivial
  | litScrutinee r => exact e.2 _ r

/-- elimination of a blocked member of a family. -/
theorem Blocked.elim {s : Tm} (h : Blocked S s) (f j : Nat) (p ms hs ix : Tm) :
    Blocked S (.elim f j p ms hs ix s) := by
  refine h.lift (fun s => .elim f j p ms hs ix s) (fun _ _ => .major) fun n e => ⟨id, fun u r => ?_⟩
  cases r with
  | iota => exact e.1 trivial
  | major r => exact e.2 _ r

/-- the elimination of the empty type never computes. -/
theorem abort_blocked (A e : Tm) : Blocked S (.abort A e) :=
  Neutral.blocked ⟨id, fun _ r => by cases r⟩

/-- a variable is neutral. -/
theorem var_neutral (n : Nat) : Neutral S (.var n) := ⟨id, fun _ r => by cases r⟩

end LambdaP.Full.Open
