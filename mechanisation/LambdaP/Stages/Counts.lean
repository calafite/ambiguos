/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Remarks

/-!
# the bound on the depth is tight for a vector of counts

for every list of numbers there is a signature with one run fact for each member, whose run unfolds
exactly that many partial constants. the interpretation at a depth justifies all the facts exactly
when the depth is at least every member. so no depth which is computed from the counts can be
smaller than the largest count.

the tests are calls of the constant of `Tight` at different numbers, and the constant `True` for a
count of zero.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.Tight

open LambdaP.Full.PlainExamples

/-- the closed boolean whose run has a given number of unfoldings. -/
def testFor : Nat → Tm
  | 0 => truth
  | n + 1 => check n

/-- one run fact for each count, after the walk. the last count is the first fact. -/
def vector : List Nat → Stages
  | [] => stages
  | u :: us => .fact (testFor u) (3 * u) :: vector us

/-- a run fact changes no declaration and no runtime code. -/
theorem vector_load (us : List Nat) : load base (vector us) = load base stages ∧
    machine base (vector us) = machine base stages ∧
    ∀ t, sourceCode base (vector us) t = sourceCode base stages t := by
  induction us with
  | nil => exact ⟨rfl, rfl, fun _ => rfl⟩
  | cons u us ih => exact ih

/-- a run fact changes no part of the interpretation. -/
theorem vector_target (depth : Nat → Nat) (us : List Nat) :
    target base depth (vector us) = target base depth stages ∧
    unrolling depth (vector us) = unrolling depth stages := by
  induction us with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih => exact ih

/-- the run of the test for a count has that many unfoldings, in three steps for each. -/
theorem test_succeeds (us : List Nat) (u : Nat) :
    Succeeds strict base (vector us) (testFor u) (3 * u) (3 * u) u := by
  obtain ⟨-, runtime, code⟩ := vector_load us
  unfold Succeeds
  rw [runtime, code]
  cases u with
  | zero => exact ⟨.con (tag 0 0 1) .nil, rfl, .con .nil, Nat.le_refl _⟩
  | succ n => exact check_runs n

/-- **every successful run of the test for a count has that many unfoldings.** -/
theorem test_unfoldings {us : List Nat} {u budget steps unfoldings : Nat}
    (h : Succeeds strict base (vector us) (testFor u) budget steps unfoldings) :
    unfoldings = u := by
  obtain ⟨_, code, run, _⟩ := h
  obtain ⟨_, code', run', _⟩ := test_succeeds us u
  rw [code] at code'
  cases code'
  exact (Eval.deterministic run run').2.1

/-- the test for a count is a closed erasable boolean after the walk. -/
theorem test_checked (u : Nat) : Judge strict base stages [] (.typed (testFor u) boolType) ∧
    (testFor u).Scoped 0 ∧ Erasable (load base stages).sig (testFor u) := by
  cases u with
  | zero =>
    exact ⟨((boolRules (naturals_in _).booleans []).2.1).source rfl, by simp [testFor, Tm.Scoped],
      by simp [testFor, Erasable]⟩
  | succ n =>
    have formed := tight_formed n
    cases formed with
    | fact _ typed closed erasable _ => exact ⟨typed, closed, erasable⟩

/-- the signature with the facts is well-formed, and keeps every judgement of the walk. -/
theorem vector_grows (us : List Nat) : WellFormed strict base (vector us) ∧
    ∀ {Γ J}, Judge strict base stages Γ J → Judge strict base (vector us) Γ J := by
  induction us with
  | nil => exact ⟨stages_formed, id⟩
  | cons u us ih =>
    obtain ⟨typed, closed, erasable⟩ := test_checked u
    have next : WellFormed strict base (vector (u :: us)) :=
      .fact ih.1 (ih.2 typed) closed (by rw [(vector_load us).1]; exact erasable)
        (test_succeeds us u)
    exact ⟨next, fun d => Judge.later (run := strictRun) next (ih.2 d)⟩

/-- the facts of the signature are the tests for the counts, one for each position. -/
theorem vector_facts {us : List Nat} {i budget : Nat} {earlier : Stages} {b : Tm} :
    HasFact (vector us) i earlier b budget ↔ ∃ before u after, us = before ++ u :: after ∧
      i = (vector after).length ∧ earlier = vector after ∧ b = testFor u ∧ budget = 3 * u := by
  induction us with
  | nil =>
    constructor
    · intro f
      cases f with
      | there f => cases f
    · rintro ⟨before, _, _, shape, _⟩
      cases before <;> cases shape
  | cons v us ih =>
    constructor
    · intro f
      cases f with
      | here => exact ⟨[], v, us, rfl, rfl, rfl, rfl, rfl⟩
      | there f =>
        obtain ⟨before, u, after, shape, rest⟩ := ih.1 f
        exact ⟨v :: before, u, after, by rw [shape]; rfl, rest⟩
    · rintro ⟨before, u, after, shape, rfl, rfl, rfl, rfl⟩
      cases before with
      | nil => cases shape; exact .here
      | cons w before =>
        cases shape
        exact .there (ih.2 ⟨before, u, after, rfl, rfl, rfl, rfl, rfl⟩)

/-- **the value of the test for a count at a depth**: `True` when the depth is at least the count,
and `False` below it. -/
theorem test_value (k u : Nat) (us : List Nat) : Judg (target base (fun _ => k) (vector us)).sig []
    (.equal ((testFor u).close (unrolling (fun _ => k) (vector us)))
      (if u ≤ k then truth else falsity) boolType) := by
  rw [(vector_target _ us).1, (vector_target _ us).2]
  cases u with
  | zero => exact .reflexive (boolRules (target_naturals k).booleans []).2.1
  | succ n =>
    have out := walk_value k k n
    rw [← check_close k n] at out
    exact out

/-- **the depth is at least every count exactly when the interpretation justifies every fact.** -/
theorem justified_iff (k : Nat) (us : List Nat) :
    Justified base (fun _ => k) (vector us) ↔ ∀ u ∈ us, u ≤ k := by
  constructor
  · intro just u mem
    obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
    have proved := just (vector_facts.2 ⟨before, u, after, rfl, rfl, rfl, rfl, rfl⟩)
    have value := test_value k u after
    by_cases le : u ≤ k
    · exact le
    exfalso
    rw [ite_eq_right le, (vector_target _ after).1] at value
    rw [(vector_target _ after).1] at proved
    have nat := target_naturals k
    have equal : Judg (walkTarget k) [] (.equal falsity truth boolType) :=
      .trans (.symm value) proved
    have wrong : Judg (walkTarget k) [] (.typed (.app true refute reflTrue) .void) :=
      .app (B := .void) (refute_typed nat.booleans) (.conv
        (.refl (nat.bool _) (boolRules nat.booleans _).2.1)
        (.idCong (.reflexive (nat.bool _)) (.symm equal)
          (.reflexive (boolRules nat.booleans _).2.1)))
    have un : Unrolled strictRun base (fun _ => k) stages :=
      WellFormed.unrolled (run := strictRun) stages_formed (NoFacts.justified (by
        intro _ _ _ _ f
        cases f with
        | there f => cases f))
    obtain ⟨w, dw⟩ := un.defines.conservative formed.pure.ordered ⟨0, .void⟩ wrong
    exact (formed.pureTheorem _ .base).kernel.consistent dw
  · intro deep i earlier b budget f
    obtain ⟨before, u, after, shape, rfl, rfl, rfl, rfl⟩ := vector_facts.1 f
    have value := test_value k u after
    rwa [ite_eq_left (deep u (by rw [shape]; simp))] at value

/-- a signature whose run facts have the given numbers of unfoldings: its facts are in one to one
correspondence with the positions of the list, and every successful run of a fact has the number at
its position. -/
structure HasCounts (r : Stages) (us : List Nat) : Prop where
  formed : WellFormed strict base r
  length : r.length = us.length + 1
  counted : ∀ p u, us[p]? = some u → ∃ earlier b budget,
    HasFact r (us.length - p) earlier b budget ∧
    (∃ steps, Succeeds strict base earlier b budget steps u) ∧
    ∀ {steps unfoldings}, Succeeds strict base earlier b budget steps unfoldings → unfoldings = u
  only : ∀ {i earlier b budget}, HasFact r i earlier b budget →
    ∃ p, p < us.length ∧ i = us.length - p

/-- the number of stages. -/
theorem vector_length (us : List Nat) : (vector us).length = us.length + 1 := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [vector, ih]

/-- the signature has the given counts. -/
theorem vector_counts (us : List Nat) : HasCounts (vector us) us where
  formed := (vector_grows us).1
  length := vector_length us
  counted := by
    intro p u found
    obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.1 found
    refine ⟨vector (us.drop (p + 1)), testFor us[p], _, vector_facts.2 ⟨us.take p, us[p],
      us.drop (p + 1), ?_, ?_, rfl, rfl, rfl⟩, ⟨_, test_succeeds _ _⟩, test_unfoldings⟩
    · rw [List.getElem_cons_drop, List.take_append_drop]
    · rw [vector_length, List.length_drop]; omega
  only := by
    intro i earlier b budget f
    obtain ⟨before, u, after, rfl, rfl, -⟩ := vector_facts.1 f
    exact ⟨before.length, by simp, by rw [vector_length]; simp⟩

/-- **tightness for a vector of counts**: for every list of numbers there is a signature with these
numbers of unfoldings which the interpretation at a depth justifies exactly when the depth is at
least every number. -/
theorem counts_are_tight (us : List Nat) : ∃ r, HasCounts r us ∧
    ∀ k, Justified base (fun _ => k) r ↔ ∀ u ∈ us, u ≤ k :=
  ⟨vector us, vector_counts us, fun k => justified_iff k us⟩

/-- the number of a stage determines its fact. -/
theorem HasFact.unique {r earlier earlier' : Stages} {i budget budget' : Nat} {b b' : Tm}
    (f : HasFact r i earlier b budget) (g : HasFact r i earlier' b' budget') :
    earlier = earlier' ∧ b = b' ∧ budget = budget' := by
  induction f with
  | here =>
    cases g with
    | here => exact ⟨rfl, rfl, rfl⟩
    | there g => exact absurd g.lt.1 (Nat.lt_irrefl _)
  | there f ih =>
    cases g with
    | here => exact absurd f.lt.1 (Nat.lt_irrefl _)
    | there g => exact ih g

/-- **a depth which is at least every count is enough**, for every signature with these counts. -/
theorem HasCounts.justified {r : Stages} {us : List Nat} {k : Nat} (h : HasCounts r us)
    (large : ∀ u ∈ us, u ≤ k) : Justified base (fun _ => k) r := by
  have deep : Deep strictRun base k r := h.formed.deep_of_bound (by
    intro i earlier b budget steps unfoldings f ran
    obtain ⟨p, small, rfl⟩ := h.only f
    obtain ⟨_, _, _, g, _, count⟩ := h.counted p us[p] (List.getElem?_eq_getElem small)
    obtain ⟨rfl, rfl, rfl⟩ := HasFact.unique f g
    rw [count ran]
    exact large _ (List.getElem_mem small))
  obtain ⟨aux, names⟩ := h.formed.auxiliary
  have settled : Settled base aux k r := WellFormed.settled (run := strictRun) h.formed names
    (strict_simulates base) Tight.formed.boolAdequate deep
  intro i earlier b budget f
  exact WellFormed.justified (run := strictRun) h.formed names settled f

/-- **no depth which is computed from the counts alone can be smaller than the largest count.** -/
theorem no_smaller_depth (depth : List Nat → Nat)
    (works : ∀ {r us}, HasCounts r us → Justified base (fun _ => depth us) r) (us : List Nat) :
    ∀ u ∈ us, u ≤ depth us :=
  (justified_iff _ us).1 (works (vector_counts us))

end LambdaP.Full.Stages.Tight
