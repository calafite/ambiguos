/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-25
-/

import LambdaP.Stages.LazyNat

/-!
# conservativity without a standard model

the union of the signatures of `LazyNat` proves, for every number, that the test succeeds at the
partial thunked number. it is conservative and consistent. no interpretation in the standard sets
validates it: an element of the initial algebra has a finite number of successors.

the union is the directed union of its finite parts. in the calculus a literal case has one premise
for each literal without a branch, so a derivation over infinitely many facts could use another fact
in each premise. the union asks that one finite part has the whole derivation.

an interpretation is stated on a typed fragment: variables, constructors, the value of a thunk and
the two constants. it is not proved that a set interpretation of the whole calculus restricts to the
fragment, because this development defines no such interpretation. a proof needs four things.

1. a definition: a set of environments for each context, a set for each type and an element for each
   term at an environment, which respect substitution and conversion, with the equations of every
   former, the universes and the families included, and with identity as equality.
2. the standard types as hypotheses: bijections of the interpreted types of the fragment with the
   sets of `Kind.set`, which carry the constructors to those of the sets, and the interpreted
   application of a thunk to the application of functions.
3. by induction on a term of the fragment: its interpretation is carried to the value of
   `Term.eval`, when the two constants have the values which the bijections give to theirs.
4. from 3, the equations and the identities of the theory hold between the values, which is
   `Interpretation.Validates`.

the terms of the fragment are typed in the calculus (`Term.typed`), so such an interpretation has an
element for each of them. `OmegaModel` shows that each finite part has an interpretation on the
fragment.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

open LambdaP.Full.PlainExamples
open LambdaP.Full.Stages.Tight (natType zero succ numeral)

/-! ## the union -/

/-- typing and conversion in the union of the signatures with finitely many facts. -/
def Union (Γ : Ctx) (J : Form) : Prop := ∃ N, Judge strict base (omega N) Γ J

/-- a judgement of a finite part holds in every larger part. -/
theorem omega_grows {N M : Nat} (le : N ≤ M) {Γ : Ctx} {J : Form}
    (d : Judge strict base (omega N) Γ J) : Judge strict base (omega M) Γ J := by
  induction le with
  | refl => exact d
  | @step M _ ih => exact Judge.later (run := strictRun) (omega_formed (M + 1)) ih

/-- two judgements of the union hold together in one finite part. -/
theorem Union.both {Γ Δ : Ctx} {J K : Form} (a : Union Γ J) (b : Union Δ K) :
    ∃ N, Judge strict base (omega N) Γ J ∧ Judge strict base (omega N) Δ K := by
  obtain ⟨N, a⟩ := a
  obtain ⟨M, b⟩ := b
  exact ⟨max N M, omega_grows (Nat.le_max_left ..) a, omega_grows (Nat.le_max_right ..) b⟩

/-- **the union proves every check.** -/
theorem union_has (n : Nat) (Γ : Ctx) :
    Union Γ (.typed (.byRun (omega n).length) (.id boolType (check n) truth)) :=
  ⟨n + 1, has (Nat.lt_succ_self n) Γ⟩

/-- **the union is conservative over its pure base.** -/
theorem union_conservative (A : Tm) (type : ∃ i, Judg base.program.sig [] (.typed A (.sort i)))
    (proof : ∃ t, Union [] (.typed t A)) : ∃ t, Judg base.program.sig [] (.typed t A) := by
  obtain ⟨t, N, d⟩ := proof
  exact conservative (omega_formed N) A type ⟨t, d⟩

/-- **the union is consistent.** -/
theorem union_consistent (t : Tm) : ¬ Union [] (.typed t .void) :=
  fun ⟨N, d⟩ => consistent (omega_formed N) t d

/-! ## the standard sets and the fragment -/

/-- the initial algebra of the functor which adds a point to the functions from the unit set. -/
inductive Lazy where
  | lz
  | ls (g : Unit → Lazy)

/-- the types of the fragment. -/
inductive Kind where
  | unit
  | bool
  | nat
  | lazy
  | thunk

/-- the type of a kind in the calculus. -/
def Kind.type : Kind → Tm
  | .unit => unitType
  | .bool => boolType
  | .nat => natType
  | .lazy => lazyType
  | .thunk => thunkType

/-- the standard set of a kind. -/
def Kind.set : Kind → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .lazy => Lazy
  | .thunk => Unit → Lazy

/-- the terms of the fragment, over variables with the given kinds. -/
inductive Term (Γ : List Kind) : Kind → Type where
  | var {k} (i : Nat) (found : Γ[i]? = some k) : Term Γ k
  | star : Term Γ .unit
  | yes : Term Γ .bool
  | no : Term Γ .bool
  | zero : Term Γ .nat
  | succ (n : Term Γ .nat) : Term Γ .nat
  | lz : Term Γ .lazy
  | ls (g : Term Γ .thunk) : Term Γ .lazy
  | force (g : Term Γ .thunk) (u : Term Γ .unit) : Term Γ .lazy
  | nonstandard : Term Γ .thunk
  | test (n : Term Γ .nat) (a : Term Γ .lazy) : Term Γ .bool

/-- the term of the calculus. -/
def Term.tm {Γ : List Kind} {k : Kind} : Term Γ k → Tm
  | .var i _ => .var i
  | .star => LazyNat.star
  | .yes => truth
  | .no => falsity
  | .zero => Tight.zero
  | .succ n => Tight.succ n.tm
  | .lz => LazyNat.lz
  | .ls g => LazyNat.ls g.tm
  | .force g u => .app true g.tm u.tm
  | .nonstandard => LazyNat.nonstandard
  | .test n a => LazyNat.test n.tm a.tm

/-- a variable of the fragment has the type of its kind. -/
theorem Kind.lookup {Γ : List Kind} {i : Nat} {k : Kind} (found : Γ[i]? = some k) :
    Lookup (Γ.map Kind.type) i k.type := by
  have closed : ∀ k : Kind, k.type.shift = k.type := fun k => by cases k <;> rfl
  induction Γ generalizing i with
  | nil => cases found
  | cons k' Γ ih =>
    cases i with
    | zero =>
      cases found
      have out := Lookup.here (Γ := Γ.map Kind.type) (A := k.type)
      rwa [closed] at out
    | succ i =>
      have out := Lookup.there (B := k'.type) (ih found)
      rwa [closed] at out

/-- **the terms of the fragment are typed in the calculus**, in every finite part of the union. -/
theorem Term.typed (N : Nat) {Γ : List Kind} {k : Kind} (t : Term Γ k) :
    Judge strict base (omega N) (Γ.map Kind.type) (.typed t.tm k.type) := by
  have nat := families_in (omega N)
  have bool := boolRules nat.numbers.booleans (Γ.map Kind.type)
  induction t with
  | var i found => exact .var (Kind.lookup found)
  | star => exact (nat.star_typed _).source rfl
  | yes => exact bool.2.1.source rfl
  | no => exact bool.2.2.source rfl
  | zero => exact (nat.numbers.zero _).source rfl
  | succ n ih =>
    exact .con (F := LambdaP.Full.Computation.naturals)
      (C := ⟨[.recursive true [] 0 .nil], .nil⟩) nat.numbers.numbers rfl rfl .nil (.cons ih .nil)
      ((nat.numbers.type _).source rfl)
  | lz => exact (nat.lz_typed _).source rfl
  | ls g ih =>
    exact .con (F := lazyFamily) (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩)
      nat.lazy rfl rfl .nil (.cons ih .nil) ((nat.lazy_form _).source rfl)
  | force g u ihg ihu => exact Judge.app ihg ihu
  | nonstandard => exact partial_typed N _
  | test n a ihn iha =>
    exact Judge.app (Judge.app ((nat.const_typed (defined_in N) _).source rfl) ihn) iha

/-- an element of the standard sets for the partial constant and for the test. -/
structure Interpretation where
  thunk : Unit → Lazy
  holds : Nat → Lazy → Bool

/-- an element of the standard set for each variable. -/
def Values (Γ : List Kind) : Type := ∀ (i : Nat) (k : Kind), Γ[i]? = some k → k.set

/-- the value of a term in the standard sets. -/
def Term.eval (I : Interpretation) {Γ : List Kind} (ρ : Values Γ) {k : Kind} : Term Γ k → k.set
  | .var i found => ρ i _ found
  | .star => ()
  | .yes => true
  | .no => false
  | .zero => (0 : Nat)
  | .succ n => Nat.succ (n.eval I ρ)
  | .lz => Lazy.lz
  | .ls g => Lazy.ls (g.eval I ρ)
  | .force g u => g.eval I ρ (u.eval I ρ)
  | .nonstandard => I.thunk
  | .test n a => I.holds (n.eval I ρ) (a.eval I ρ)

/-- the interpretation validates a theory: convertible terms have one value, and the two sides of a
proved identity have one value. -/
structure Interpretation.Validates (I : Interpretation) (T : Ctx → Form → Prop) : Prop where
  equal : ∀ {Γ : List Kind} {k : Kind} (a b : Term Γ k),
    T (Γ.map Kind.type) (.equal a.tm b.tm k.type) → ∀ ρ, a.eval I ρ = b.eval I ρ
  proof : ∀ {Γ : List Kind} {k : Kind} (a b : Term Γ k) {p : Tm},
    T (Γ.map Kind.type) (.typed p (.id k.type a.tm b.tm)) → ∀ ρ, a.eval I ρ = b.eval I ρ

/-! ## no standard interpretation -/

/-- the numeral of a number, as a term of the fragment. -/
def Term.number {Γ : List Kind} : Nat → Term Γ .nat
  | 0 => .zero
  | n + 1 => .succ (Term.number n)

/-- the term of a numeral. -/
theorem Term.number_tm {Γ : List Kind} (n : Nat) : (Term.number n : Term Γ .nat).tm = numeral n :=
    by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Term.number, Term.tm, ih, numeral]

/-- the value of a numeral. -/
theorem Term.number_eval {Γ : List Kind} (I : Interpretation) (ρ : Values Γ) (n : Nat) :
    (Term.number n : Term Γ .nat).eval I ρ = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- **every standard thunked number fails the test at all large numbers.** -/
theorem Interpretation.Validates.bounded {I : Interpretation} (h : I.Validates Union) (a : Lazy) :
    ∃ rank : Nat, ∀ n, rank < n → I.holds n a = false := by
  induction a with
  | lz =>
    refine ⟨0, fun n large => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have eq : Union [natType] (.equal (LazyNat.test (succ (.var 0)) lz) falsity boolType) :=
        ⟨0, ((families_in _).test_lz (defined_in 0) (.var .here)).source rfl⟩
      exact h.equal (Γ := [.nat]) (.test (.succ (.var 0 rfl)) .lz) .no eq
        (fun | 0, _, e => by cases e; exact n)
  | ls g ih =>
    obtain ⟨rank, fails⟩ := ih ()
    refine ⟨rank + 1, fun n large => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have eq : Union [thunkType, natType] (.equal (test (succ (.var 1)) (ls (.var 0)))
          (test (.var 1) (.app true (.var 0) star)) boolType) :=
        ⟨0, ((families_in _).test_ls (defined_in 0) (.var (.there .here)) (.var .here)).source rfl⟩
      have same := h.equal (Γ := [.thunk, .nat])
        (.test (.succ (.var 1 rfl)) (.ls (.var 0 rfl))) (.test (.var 1 rfl) (.force (.var 0 rfl)
          .star)) eq (fun | 0, _, e => by cases e; exact g
                          | 1, _, e => by cases e; exact n)
      exact Eq.trans same (fails n (by omega))

/-- a proof that a closed check is `True` gives its value. -/
theorem Interpretation.Validates.closed {I : Interpretation} {T : Ctx → Form → Prop}
    (h : I.Validates T) (n : Term [] .nat) {p : Tm}
    (d : T [] (.typed p (.id boolType (LazyNat.test n.tm infinite) truth))) (ρ : Values []) :
    I.holds (n.eval I ρ) (I.thunk ()) = true :=
  h.proof (Γ := []) (.test n (.force .nonstandard .star)) .yes d ρ

/-- **the union has no interpretation in the standard sets.** the test succeeds at every number, and
fails above the rank of the element which interprets the partial thunked number. -/
theorem no_standard : ¬ ∃ I : Interpretation, I.Validates Union := by
  rintro ⟨I, h⟩
  obtain ⟨rank, fails⟩ := h.bounded (I.thunk ())
  have none : Values [] := fun _ _ e => by cases e
  have same := h.closed (Term.number (rank + 1)) (by
    rw [Term.number_tm]; exact union_has (rank + 1) []) none
  rw [Term.number_eval, fails _ (Nat.lt_succ_self rank)] at same
  cases same

end LambdaP.Full.Stages.LazyNat
