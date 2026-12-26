/-
author: Walter Linhares
created: 2026-12-25
modified: 2026-12-25
-/

import LambdaP.Stages.OmegaModel
import LambdaP.Stages.References

/-!
# the test of the thunked numbers as a recursive function

the test is a structurally recursive block, as the paper writes it, and not a definition with the
recursor. in the kernel both are the same term. at runtime a clause of the block calls the test at
the predecessor, so a call computes only the test which it needs. the run at `n` takes
`7 * (n + 1)` steps and `n + 2` partial unfoldings, which is 28 steps and 5 unfoldings at three.

the translation of the run fact at `n` is true exactly from depth `n` on, which is less than the
number of unfoldings. a sharing run unfolds the partial constant once for every `n`, so the number
of its unfoldings is no bound on the depth.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

open LambdaP.Full.PlainExamples
open LambdaP.Full.Computation (naturals)
open LambdaP.Full.Stages.Tight (natType zero succ numeral natValue natCode)

/-! ## the signature -/

/-- the test as a structural block: the recursion on the number with the methods of the recursor. -/
def testBlock : Block := ⟨0, 1, [], .nil, .cons motive .nil, methods⟩

/-- the prefix with the recursive test. -/
def recursive : Stages := [.block testBlock fun _ => testFun]

/-- the recursive test and the partial constant. -/
def direct : Stages := .partials block :: recursive

/-- the recursive test is well-formed. its kernel term is the body of the test of `LazyNat`. -/
theorem recursive_formed : WellFormed strict base recursive := by
  refine .block (F := naturals) (.base formed) rfl ?_
  intro j M h
  cases j with
  | succ j => cases j <;> cases h
  | zero =>
    cases h
    have nat := families_in []
    refine ⟨⟨rfl, rfl⟩, ⟨⟨0, (nat.fun_form []).source rfl⟩, (nat.body_typed []).source rfl⟩, ?_,
      rfl⟩
    change Erasable _ testBody
    simp [Erasable, Tm.shift, Tm.rename]

/-- the recursive test and the partial constant are well-formed. -/
theorem direct_formed : WellFormed strict base direct := block_formed recursive_formed ⟨rfl, rfl⟩

/-- there is no run fact before the check. -/
theorem direct_facts : NoFacts direct := by
  intro _ _ _ _ f
  cases f with
  | there f => cases f with
    | there f => cases f

/-- the check at a number is a boolean. -/
theorem direct_typed (n : Nat) : Judge strict base direct [] (.typed (check n) boolType) := by
  have nat := families_in direct
  have number : Judge strict base direct [] (.typed (.app true (.const 0) (numeral n)) testType) :=
    Judge.app ((nat.const_typed rfl []).source rfl) ((nat.numbers.numeral [] n).source rfl)
  exact Judge.app number (Judge.app (.partialConst (d := ⟨1, thunkType, witness, body nonstandard⟩)
    rfl) ((nat.star_typed []).source rfl))

/-! ## the run -/

/-- the machine of the signature. -/
abbrev runtime : Runtime := machine base direct

/-- the code of the clause at a successor, under the binder of the thunked number: a case which
calls the test at the predecessor and at the value of the thunk. -/
def stepCase : Expr :=
  .case (.var 0) (.alt (tag 3 0 0) (.con (tag 0 0 0) .nil)
    (.alt (tag 3 0 1) (.app (.app (.glob (totalName 0)) (.var 2))
      (.app (.var 0) (.con (tag 2 0 0) .nil))) .noalt))

/-- the code of the recursive test under the binder of the number. -/
def testCase : Expr :=
  .case (.var 0) (.alt (tag 1 0 0) (.lam (.con (tag 0 0 1) .nil))
    (.alt (tag 1 0 1) (.lam stepCase) .noalt))

/-- the compiled recursive test. -/
theorem recursive_global : runtime.globals (totalName 0) = some (.lam testCase) := rfl

/-- the compiled partial constant. -/
theorem direct_global : runtime.globals (.part 1) =
    some (.lam (.con (tag 3 0 1) (.pair (.glob (.part 1)) .nil))) := rfl

/-- the code of a check. -/
theorem direct_code (n : Nat) : sourceCode base direct (check n) = some (checkCode n) := by
  have code := (numeral_code direct n).2
  unfold sourceCode at code ⊢
  simp only [eraseWith, code]
  rfl

/-- the test at `n` and at the partial thunked number costs seven steps and one unfolding for each
successor, besides the cost of the number. -/
theorem test_runs (n : Nat) : ∀ {env : Val} {number a : Expr} {s u : Nat},
    Eval runtime env number 0 0 (natValue n) → Eval runtime env a s u lazyValue →
    Eval runtime env (.app (.app (.glob (totalName 0)) number) a) (s + 7 * n + 4) (u + n)
      trueValue := by
  induction n with
  | zero =>
    intro env number a s u dn da
    have out := Eval.app (s₃ := 0) (u₃ := 0) (.app (s₁ := 1) (u₁ := 0)
      (.glob (name := totalName 0) (s := 0) (u := 0) recursive_global .lam) dn
      (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl .lam)) da (.con .nil)
    have steps : 1 + 0 + (0 + 0 + 1) + 1 + s + 0 + 1 = s + 7 * 0 + 4 := by omega
    have unfoldings : 0 + 0 + (0 + 0) + u + 0 = u + 0 := by omega
    rw [steps, unfoldings] at out
    exact out
  | succ n ih =>
    intro env number a s u dn da
    have force : Eval runtime (.pair thunkValue (.pair lazyValue (.pair (natValue n)
        (.pair (natValue (n + 1)) .nil)))) (.app (.var 0) (.con (tag 2 0 0) .nil)) 2 1 lazyValue :=
      .app (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 1) (.var rfl) (.con .nil)
        (.con (.pair (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0)
          (.glob (name := .part 1) (s := 0) (u := 0) direct_global .lam) .nil))
    have out := Eval.app (.app (s₁ := 1) (u₁ := 0)
      (.glob (name := totalName 0) (s := 0) (u := 0) recursive_global .lam) dn
      (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl .lam)) da
      (.caseCon (s₁ := 0) (u₁ := 0) (.var rfl) rfl (ih (number := .var 2) (.var rfl) force))
    have steps : 1 + 0 + (0 + 0 + 1) + 1 + s + (0 + (2 + 7 * n + 4) + 1) + 1 =
        s + 7 * (n + 1) + 4 := by omega
    have unfoldings : 0 + 0 + (0 + 0) + u + (0 + (1 + n)) = u + (n + 1) := by omega
    rw [steps, unfoldings] at out
    exact out

/-- **the check at `n` runs in `7 * (n + 1)` steps with `n + 2` partial unfoldings.** -/
theorem direct_runs (n : Nat) :
    Succeeds strict base direct (check n) (7 * (n + 1)) (7 * (n + 1)) (n + 2) := by
  have number : Eval runtime .nil (.app (.glob (.part 1)) (.con (tag 2 0 0) .nil)) 3 2 lazyValue :=
    .app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 1)
      (.glob (name := .part 1) (s := 0) (u := 0) direct_global .lam) (.con .nil)
      (.con (.pair (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0)
        (.glob (name := .part 1) (s := 0) (u := 0) direct_global .lam) .nil))
  have out := test_runs n (Tight.numeral_runs runtime .nil n) number
  have steps : 3 + 7 * n + 4 = 7 * (n + 1) := by omega
  have unfoldings : 2 + n = n + 2 := by omega
  rw [steps, unfoldings] at out
  exact ⟨checkCode n, direct_code n, out, Nat.le_refl _⟩

/-! ## the sharing run -/

/-- the value of the recursive test. -/
def testFunction : Val := .clos .nil testCase

/-- when the table has both globals, the test at `n` makes one reference to the partial constant for
each successor, besides those of the number, and unfolds nothing. -/
theorem test_refers {c : Cache} (test : c (totalName 0) = some testFunction)
    (thunk : c (.part 1) = some thunkValue) (n : Nat) :
    ∀ {env : Val} {number a : Expr} {m : Nat},
      Referenced runtime c env number c 0 0 (natValue n) →
      Referenced runtime c env a c 0 m lazyValue →
      Referenced runtime c env (.app (.app (.glob (totalName 0)) number) a) c 0 (m + n)
        trueValue := by
  induction n with
  | zero =>
    intro env number a m dn da
    have out := Referenced.app (n₃ := 0) (.app (n₁ := 0) (.hit (name := totalName 0) test) dn
      (.caseCon (n₁ := 0) (n₂ := 0) (.var rfl) rfl .lam)) da (.con .nil)
    have references : 0 + 0 + (0 + 0) + m + 0 = m + 0 := by omega
    rw [references] at out
    exact out
  | succ n ih =>
    intro env number a m dn da
    have force : Referenced runtime c (.pair thunkValue (.pair lazyValue (.pair (natValue n)
        (.pair (natValue (n + 1)) .nil)))) (.app (.var 0) (.con (tag 2 0 0) .nil)) c 0 1
          lazyValue :=
      .app (n₁ := 0) (n₂ := 0) (n₃ := 1) (.var rfl) (.con .nil)
        (.con (.pair (n₁ := 1) (n₂ := 0) (.hit (name := .part 1) thunk) .nil))
    have out := Referenced.app (.app (n₁ := 0) (.hit (name := totalName 0) test) dn
      (.caseCon (n₁ := 0) (n₂ := 0) (.var rfl) rfl .lam)) da
      (.caseCon (n₁ := 0) (.var rfl) rfl (ih (number := .var 2) (.var rfl) force))
    have references : 0 + 0 + (0 + 0) + m + (0 + (1 + n)) = m + (n + 1) := by omega
    rw [references] at out
    exact out

/-- **the sharing run of the check at `n` unfolds the partial constant once**, and makes `n + 2`
references to it. -/
theorem direct_refers (n : Nat) : Refers base direct (check n) 1 (n + 2) := by
  let c₁ : Cache := Cache.set (fun _ => none) (totalName 0) testFunction
  let c₂ : Cache := c₁.set (.part 1) thunkValue
  have test : c₂ (totalName 0) = some testFunction := rfl
  have thunk : c₂ (.part 1) = some thunkValue := rfl
  have first : Referenced runtime (fun _ => none) .nil (.glob (totalName 0)) c₁ 0 0 testFunction :=
    .miss (name := totalName 0) (u := 0) (n := 0) rfl recursive_global .lam
  have number : Referenced runtime c₁ .nil (.app (.glob (.part 1)) (.con (tag 2 0 0) .nil)) c₂ 1 2
      lazyValue :=
    .app (u₁ := 1) (n₁ := 1) (u₂ := 0) (n₂ := 0) (u₃ := 0) (n₃ := 1)
      (.miss (name := .part 1) (u := 0) (n := 0) rfl direct_global .lam) (.con .nil)
      (.con (.pair (u₁ := 0) (n₁ := 1) (u₂ := 0) (n₂ := 0) (.hit (name := .part 1) thunk) .nil))
  have numeral := References.numeral_refers runtime c₁ .nil n
  refine ⟨checkCode n, direct_code n, Referenced.makes (c' := c₂) ?_⟩
  cases n with
  | zero =>
    exact .app (u₁ := 0) (n₁ := 0) (u₂ := 1) (n₂ := 2) (u₃ := 0) (n₃ := 0)
      (.app (u₁ := 0) (n₁ := 0) (u₂ := 0) (n₂ := 0) (u₃ := 0) (n₃ := 0) first numeral
        (.caseCon (u₁ := 0) (n₁ := 0) (u₂ := 0) (n₂ := 0) (.var rfl) rfl .lam)) number (.con .nil)
  | succ n =>
    have force : Referenced runtime c₂ (.pair thunkValue (.pair lazyValue (.pair (natValue n)
        (.pair (natValue (n + 1)) .nil)))) (.app (.var 0) (.con (tag 2 0 0) .nil)) c₂ 0 1
          lazyValue :=
      .app (n₁ := 0) (n₂ := 0) (n₃ := 1) (.var rfl) (.con .nil)
        (.con (.pair (n₁ := 1) (n₂ := 0) (.hit (name := .part 1) thunk) .nil))
    have out := Referenced.app
      (.app (u₁ := 0) (n₁ := 0) (u₂ := 0) (n₂ := 0) (u₃ := 0) (n₃ := 0) first numeral
        (.caseCon (u₁ := 0) (n₁ := 0) (u₂ := 0) (n₂ := 0) (.var rfl) rfl .lam)) number
      (.caseCon (u₁ := 0) (n₁ := 0) (.var rfl) rfl
        (test_refers test thunk n (number := .var 2) (.var rfl) force))
    have references : 0 + 0 + 0 + 2 + (0 + (1 + n)) = n + 1 + 2 := by omega
    rw [references] at out
    exact out

/-! ## the translation -/

/-- the pure target of the signature. -/
abbrev directTarget (k : Nat) : Signature := (uniformTarget base k direct).sig

/-- **the translated check at `n` is `True` exactly when the depth is at least `n`**, and `False`
otherwise. -/
theorem direct_value (k n : Nat) : Judg (directTarget k) []
    (.equal ((check n).close (uniform k direct)) (quoteBool (decide (n ≤ k))) boolType) := by
  have nat : Families (directTarget k) := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have found : Families.Defined (directTarget k) := rfl
  have shape : (check n).close (uniform k direct) =
      test (numeral n) (.app true (unroll (uniform k recursive) block k 1) star) := by
    simp only [Tm.close, Tight.numeral_close]
    rfl
  have number := Judg.trans (.appCong (B := lazyType)
    (nat.level_quote (uniform k recursive) k []) (.reflexive (nat.star_typed [])))
    (nat.force_quote (Lazy.tower k) [])
  have out := (nat.test_equal found (.reflexive (nat.numbers.numeral [] n)) number).trans
    (nat.test_quote found n (Lazy.tower k))
  rw [Lazy.rank_tower] at out
  rw [shape]
  exact out

/-- the translation of the check at `n` is true from depth `n` on, and false below. -/
theorem direct_depth (n k : Nat) :
    (n ≤ k → TrueAt base direct (check n) k) ∧ (k < n → FalseAt base direct (check n) k) := by
  have out := direct_value k n
  constructor
  · intro deep
    rw [decide_eq_true deep] at out
    exact .of_value direct_formed direct_facts out
  · intro shallow
    rw [decide_eq_false (by omega)] at out
    exact .of_value direct_formed direct_facts out

/-! ## the run facts -/

/-- **the test of the thunked numbers, for every number.** the signature with the run fact at `n` is
well-formed, and the rule for run facts gives its proof. the run takes `7 * (n + 1)` steps and
`n + 2` partial unfoldings. the sharing run has one unfolding. the translation is true exactly from
depth `n` on, so for `n ≥ 2` the number of unfoldings of a sharing run is no bound, and the number
of unfoldings without sharing is never the least depth. -/
theorem lazy_test (n : Nat) :
    WellFormed strict base (.fact (check n) (7 * (n + 1)) :: direct) ∧
      Judge strict base (.fact (check n) (7 * (n + 1)) :: direct) []
        (.typed (.byRun 2) (claim (check n))) ∧
      Succeeds strict base direct (check n) (7 * (n + 1)) (7 * (n + 1)) (n + 2) ∧
      Refers base direct (check n) 1 (n + 2) ∧
      ∀ k, (n ≤ k → TrueAt base direct (check n) k) ∧ (k < n → FalseAt base direct (check n) k) :=
  have ⟨_, code, run, small⟩ := direct_runs n
  ⟨.fact direct_formed (direct_typed n) (check_scoped n) (check_erasable _ n) (direct_runs n),
    .byRun .here (direct_typed n) (check_scoped n) code run small, direct_runs n, direct_refers n,
    direct_depth n⟩

/-- **the test at three**: 28 steps and five partial unfoldings, one unfolding in the sharing run.
the translation is false at depths one and two, and true at depth three. -/
theorem lazy_three :
    WellFormed strict base (.fact (check 3) 28 :: direct) ∧
      Succeeds strict base direct (check 3) 28 28 5 ∧ Refers base direct (check 3) 1 5 ∧
      FalseAt base direct (check 3) 1 ∧ FalseAt base direct (check 3) 2 ∧
      TrueAt base direct (check 3) 3 :=
  have ⟨formed, _, runs, refers, depth⟩ := lazy_test 3
  ⟨formed, runs, refers, (depth 1).2 (by omega), (depth 2).2 (by omega), (depth 3).1 (by omega)⟩

end LambdaP.Full.Stages.LazyNat
