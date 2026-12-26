/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-22
-/

/-!
# thunked natural numbers

the denotational content of the paper's theorem on thunked naturals: every
finite set of the run facts holds in some finite unrolling, no single element
satisfies all of them, and the uniform statement is refutable. no run fact is
used in the refutation.
-/

namespace LambdaP

/-- the strictly positive type of thunked naturals. -/
inductive LazyNat where
  | zero
  | succ (rest : Unit → LazyNat)

/-- whether the thunked number is at least the given numeral. -/
def has_at_least : Nat → LazyNat → Bool
  | 0, _ => true
  | _ + 1, .zero => false
  | n + 1, .succ rest => has_at_least n (rest ())

/-- the iterate of the partial constant's body, starting from the witness
which returns zero. -/
def approximant : Nat → LazyNat
  | 0 => .zero
  | n + 1 => .succ fun _ => approximant n

/-- the finite rank of a thunked number. -/
def LazyNat.rank : LazyNat → Nat
  | .zero => 0
  | .succ rest => (rest ()).rank + 1

/-- an iterate passes exactly the tests up to its depth. -/
theorem approximant_passes (depth test : Nat) :
    has_at_least test (approximant depth) = true ↔ test ≤ depth := by
  induction depth generalizing test with
  | zero => cases test <;> simp [approximant, has_at_least]
  | succ depth ih =>
      cases test with
      | zero => simp [has_at_least]
      | succ test => simp [approximant, has_at_least, ih]

/-- **finite satisfiability.** any bounded family of the run facts holds at one
depth, so each finite set of them is interpreted. -/
theorem finite_facts (bound : Nat) :
    ∃ value : LazyNat, ∀ test, test ≤ bound → has_at_least test value = true :=
  ⟨approximant bound, fun test small => (approximant_passes bound test).mpr small⟩

/-- every element fails the test one above its rank. -/
theorem above_rank (value : LazyNat) :
    has_at_least (value.rank + 1) value = false := by
  induction value with
  | zero => rfl
  | succ rest ih => exact ih ()

/-- **no uniform proof.** no element passes every test, so the universally
quantified statement is refutable for every interpretation of the constant. -/
theorem not_uniform (value : LazyNat) : ¬ ∀ test, has_at_least test value = true := by
  intro every
  have passed := every (value.rank + 1)
  rw [above_rank] at passed
  cases passed

/-- **ω-inconsistency without a standard model.** each finite family of
instances is satisfiable while the whole family is not. -/
theorem omega_split :
    (∀ bound, ∃ value, ∀ test, test ≤ bound → has_at_least test value = true) ∧
      ¬ ∃ value, ∀ test, has_at_least test value = true :=
  ⟨finite_facts, fun ⟨value, every⟩ => not_uniform value every⟩

end LambdaP
