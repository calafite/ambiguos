/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Omega
import LambdaP.Open.PureTheorem

/-!
# every finite part has a standard interpretation

the union of `Omega` has no interpretation in the standard sets. each of its finite parts has one:
    the
partial constant is a tower of `LS` which is higher than every number with a fact. so the notion of
an interpretation can be met, and only the union refutes it.

a term of the fragment is translated to the pure target. at closed values it is convertible to the
closed term of its value, and convertible closed values are equal.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

open LambdaP.Full.PlainExamples
open LambdaP.Full.Stages.Tight (natType zero succ numeral)

variable {S : Signature} {Γ : Ctx}

/-! ## closed terms of the standard sets -/

/-- the number of successors of a thunked number. -/
def Lazy.rank : Lazy → Nat
  | .lz => 0
  | .ls g => (g ()).rank + 1

/-- the thunked number with a given number of successors. -/
def Lazy.tower : Nat → Lazy
  | 0 => .lz
  | n + 1 => .ls fun _ => Lazy.tower n

/-- the rank of a tower. -/
theorem Lazy.rank_tower (n : Nat) : (Lazy.tower n).rank = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- the rank determines a thunked number. -/
theorem Lazy.eq_of_rank (a : Lazy) : ∀ b : Lazy, a.rank = b.rank → a = b := by
  induction a with
  | lz =>
    intro b same
    cases b with
    | lz => rfl
    | ls h => exact absurd same (Nat.succ_ne_zero _).symm
  | ls g ih =>
    intro b same
    cases b with
    | lz => exact absurd same (Nat.succ_ne_zero _)
    | ls h =>
      have : g = h := funext fun _ => ih () (h ()) (Nat.succ.inj same)
      rw [this]

/-- the closed term of a thunked number. -/
def Lazy.quote : Lazy → Tm
  | .lz => LazyNat.lz
  | .ls g => LazyNat.ls (.lam true unitType (g ()).quote)

/-- the closed term of a boolean. -/
abbrev quoteBool (b : Bool) : Tm := if b then truth else falsity

/-- the closed term of an element. -/
def Kind.quote : (k : Kind) → k.set → Tm
  | .unit, _ => star
  | .bool, b => quoteBool b
  | .nat, n => numeral n
  | .lazy, a => Lazy.quote a
  | .thunk, g => .lam true unitType (Lazy.quote (g ()))

/-- the closed term of a thunked number has no variable. -/
theorem Lazy.quote_scoped (a : Lazy) : ∀ m, a.quote.Scoped m := by
  induction a with
  | lz => intro m; simp [Lazy.quote, Tm.Scoped]
  | ls g ih => intro m; simp [Lazy.quote, Tm.Scoped, ih () (m + 1)]

namespace Families

/-- the closed term of a thunked number is typed. -/
theorem quote_lazy (h : Families S) (a : Lazy) : ∀ Γ, Judg S Γ (.typed a.quote lazyType) := by
  induction a with
  | lz => exact fun Γ => h.lz_typed Γ
  | ls g ih => exact fun Γ => h.ls_typed (.lam (h.unit_form _) (h.lazy_form _) (ih () _))

/-- the closed term of an element is typed. -/
theorem quote_typed (h : Families S) {k : Kind} (x : k.set) (Γ : Ctx) :
    Judg S Γ (.typed (k.quote x) k.type) := by
  cases k with
  | unit => exact h.star_typed Γ
  | bool =>
    cases x with
    | true => exact (boolRules h.numbers.booleans Γ).2.1
    | false => exact (boolRules h.numbers.booleans Γ).2.2
  | nat => exact h.numbers.numeral Γ x
  | lazy => exact h.quote_lazy x Γ
  | thunk => exact .lam (h.unit_form _) (h.lazy_form _) (h.quote_lazy _ _)

/-- the value of a constant thunk. -/
theorem force_quote (h : Families S) (a : Lazy) (Γ : Ctx) :
    Judg S Γ (.equal (.app true (.lam true unitType a.quote) star) a.quote lazyType) := by
  have out := Judg.beta (k := true) (B := lazyType) (h.unit_form Γ) (h.lazy_form _)
    (h.quote_lazy a _) (h.star_typed Γ)
  rwa [show a.quote.inst star = a.quote from closed_subst (a.quote_scoped 0) _] at out

/-- a test respects equal arguments. -/
theorem test_equal (h : Families S) (found : Defined S) {n n' a a' : Tm}
    (dn : Judg S Γ (.equal n n' natType)) (da : Judg S Γ (.equal a a' lazyType)) :
    Judg S Γ (.equal (test n a) (test n' a') boolType) :=
  .appCong (B := boolType) (.appCong (B := testType) (.reflexive (h.const_typed found _)) dn) da

/-- **the test at closed values compares the number with the rank.** -/
theorem test_quote (h : Families S) (found : Defined S) (n : Nat) : ∀ a : Lazy,
    Judg S Γ (.equal (test (numeral n) a.quote) (quoteBool (decide (n ≤ a.rank))) boolType) := by
  induction n with
  | zero => intro a; exact h.test_zero found (h.quote_lazy a _)
  | succ n ih =>
    intro a
    cases a with
    | lz => exact h.test_lz found (h.numbers.numeral _ n)
    | ls g =>
      have step := h.test_ls found (h.numbers.numeral Γ n)
        (.lam (h.unit_form _) (h.lazy_form _) (h.quote_lazy (g ()) _))
      have value := (step.trans (h.test_equal found (.reflexive (h.numbers.numeral _ n))
        (h.force_quote (g ()) _))).trans (ih (g ()))
      have same : decide (n + 1 ≤ (Lazy.ls g).rank) = decide (n ≤ (g ()).rank) :=
        decide_eq_decide.2 Nat.succ_le_succ_iff
      rw [same]
      exact value

/-- the comparison of closed booleans. -/
theorem bool_inj (kernel : PureKernel S) {b c : Bool}
    (eq : Judg S [] (.equal (quoteBool b) (quoteBool c) boolType)) : b = c := by
  cases b <;> cases c
  · rfl
  · exact absurd (kernel.disjoint eq) (by decide)
  · exact absurd (kernel.disjoint eq) (by decide)
  · rfl

/-- convertible closed thunked numbers are equal. -/
theorem lazy_inj (h : Families S) (found : Defined S) (kernel : PureKernel S) {a b : Lazy}
    (eq : Judg S [] (.equal a.quote b.quote lazyType)) : a = b := by
  have compare : ∀ n, decide (n ≤ a.rank) = decide (n ≤ b.rank) := fun n =>
    bool_inj kernel (.trans (.symm (h.test_quote found n a)) (.trans
      (h.test_equal found (.reflexive (h.numbers.numeral _ n)) eq) (h.test_quote found n b)))
  refine Lazy.eq_of_rank a b (Nat.le_antisymm ?_ ?_)
  · exact of_decide_eq_true ((compare a.rank).symm.trans (decide_eq_true (Nat.le_refl _)))
  · exact of_decide_eq_true ((compare b.rank).trans (decide_eq_true (Nat.le_refl _)))

/-- convertible numerals are equal. -/
theorem nat_inj (h : Families S) (found : Defined S) (kernel : PureKernel S) {n m : Nat}
    (eq : Judg S [] (.equal (numeral n) (numeral m) natType)) : n = m := by
  have compare : ∀ r, decide (n ≤ r) = decide (m ≤ r) := by
    intro r
    have out := bool_inj kernel (.trans (.symm (h.test_quote found n (Lazy.tower r))) (.trans
      (h.test_equal found eq (.reflexive (h.quote_lazy _ _)))
          (h.test_quote found m (Lazy.tower r))))
    rwa [Lazy.rank_tower] at out
  refine Nat.le_antisymm ?_ ?_
  · exact of_decide_eq_true ((compare m).trans (decide_eq_true (Nat.le_refl _)))
  · exact of_decide_eq_true ((compare n).symm.trans (decide_eq_true (Nat.le_refl _)))

/-- **convertible closed values are equal.** -/
theorem quote_inj (h : Families S) (found : Defined S) (kernel : PureKernel S) {k : Kind}
    {x y : k.set} (eq : Judg S [] (.equal (k.quote x) (k.quote y) k.type)) : x = y := by
  cases k with
  | unit => rfl
  | bool => exact bool_inj kernel eq
  | nat => exact h.nat_inj found kernel eq
  | lazy => exact h.lazy_inj found kernel eq
  | thunk =>
    have forced : Judg S [] (.equal (.app true (.lam true unitType (Lazy.quote (x ()))) star)
        (.app true (.lam true unitType (Lazy.quote (y ()))) star) lazyType) :=
      .appCong (B := lazyType) eq (.reflexive (h.star_typed _))
    have same := h.lazy_inj found kernel (.trans (.symm (h.force_quote (x ()) _)) (.trans forced
      (h.force_quote (y ()) _)))
    exact funext fun _ => same

end Families

/-! ## the interpretation of a finite part -/

/-- the depth at which the first facts are justified. -/
abbrev depth (N : Nat) : Nat → Nat := fun _ => N + 1

/-- the pure target of a finite part. -/
abbrev goal (N : Nat) : Signature := (target base (depth N) (omega N)).sig

/-- the translation of a finite part. -/
abbrev into (N : Nat) : Closing := unrolling (depth N) (omega N)

/-- a run fact changes no part of the interpretation. -/
theorem omega_target (d : Nat → Nat) (N : Nat) : target base d (omega N) = target base d common ∧
    unrolling d (omega N) = unrolling d common := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih => exact ih

/-- the families are in the target. -/
theorem goal_families (N : Nat) : Families (goal N) := by
  rw [goal, (omega_target _ N).1]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- the test is a constant of the target, with the same body. -/
theorem goal_defined (N : Nat) : Families.Defined (goal N) := by
  rw [goal, (omega_target _ N).1]; rfl

/-- the finite part is interpreted in its target. -/
theorem goal_unrolled (N : Nat) : Unrolled strictRun base (depth N) (omega N) := by
  have deep : Deep strictRun base (N + 1) (omega N) := by
    intro i earlier b budget f
    obtain ⟨n, small, rfl, rfl, rfl⟩ := omega_facts f
    exact ⟨_, _, check_succeeds n n, by omega⟩
  exact WellFormed.interpretation (run := strictRun) (omega_formed N) (strict_simulates base)
    formed.boolAdequate deep

/-- the target is an ordered signature. -/
theorem goal_ordered (N : Nat) : Ordered (goal N) :=
  (goal_unrolled N).defines.ordered formed.pure.ordered

/-- the unrolling of the partial constant. -/
abbrev levelAt (N j : Nat) : Tm := unroll (unrolling (depth N) [.total 0 testFun testBody]) block j
    1

/-- one step of the unrolling. -/
theorem level_succ (N j : Nat) (closed : (levelAt N j).Scoped 0) :
    levelAt N (j + 1) = body (levelAt N j) := by
  have same : (levelAt N j).shift = levelAt N j := closed_rename closed _
  change Tm.lam true unitType (LazyNat.ls (levelAt N j)) = _
  rfl

/-- the unrolling at a depth is the closed term of the tower of that height. -/
theorem level_value (N j : Nat) : ∀ Γ, Judg (goal N) Γ (.equal (levelAt N j)
    (Kind.thunk.quote fun _ => Lazy.tower j) thunkType) := by
  have nat := goal_families N
  induction j with
  | zero => exact fun Γ => .reflexive (.lam (nat.unit_form _) (nat.lazy_form _) (nat.lz_typed _))
  | succ j ih =>
    intro Γ
    have shape : levelAt N (j + 1) = body (levelAt N j) :=
      level_succ N j ((ih []).ends (goal_ordered N).checked .nil).1.scoped
    rw [shape]
    exact .lamCong (.reflexive (nat.unit_form _)) (nat.lazy_form _) (nat.ls_equal (ih _))

/-- the partial constant is translated to its unrolling. -/
theorem into_partial (N : Nat) : (into N).name 1 = levelAt N (N + 1) := by
  rw [into, (omega_target _ N).2]; rfl

/-- the test is translated to itself. -/
theorem into_test (N : Nat) : (into N).name 0 = .const 0 := by
  rw [into, (omega_target _ N).2]; rfl

/-- the standard sets with a tower for the partial constant and the comparison of ranks for the
test. -/
def standard (N : Nat) : Interpretation where
  thunk _ := Lazy.tower (N + 1)
  holds n a := decide (n ≤ a.rank)

/-- the closed terms for the variables of a context. -/
def closedValues {Γ : List Kind} (ρ : Values Γ) : Sub := fun i =>
  match h : Γ[i]? with
  | some k => k.quote (ρ i k h)
  | none => .litTy

/-- the closed term for a variable. -/
theorem closedValues_at {Γ : List Kind} (ρ : Values Γ) {i : Nat} {k : Kind} (h : Γ[i]? = some k) :
    closedValues ρ i = k.quote (ρ i k h) := by
  unfold closedValues
  split
  · rename_i k' h'
    cases h.symm.trans h'
    rfl
  · rename_i h'
    cases h.symm.trans h'

/-- the type of a kind has no variable. -/
theorem Kind.type_subst (k : Kind) (σ : Sub) : k.type.subst σ = k.type := by cases k <;> rfl

/-- the type of a kind is not changed by the translation. -/
theorem Kind.type_close (k : Kind) (κ : Closing) : k.type.close κ = k.type := by cases k <;> rfl

/-- the type of a variable of a context of the fragment. -/
theorem lookup_kind {Γ : List Kind} {n : Nat} {A : Tm} (h : Lookup (Γ.map Kind.type) n A) :
    ∃ k, Γ[n]? = some k ∧ A = k.type := by
  induction Γ generalizing n A with
  | nil => cases h
  | cons k Γ ih =>
    cases h with
    | here => exact ⟨k, rfl, by cases k <;> rfl⟩
    | there h =>
      obtain ⟨k', found, rfl⟩ := ih h
      exact ⟨k', found, by cases k' <;> rfl⟩

/-- the closed values are a substitution for the translated context. -/
theorem closedValues_typed (N : Nat) {Γ : List Kind} (ρ : Values Γ) :
    SubTyped (goal N) (closedValues ρ) (closeCtx (into N) (Γ.map Kind.type)) [] := by
  intro n A h
  have ctx : closeCtx (into N) (Γ.map Kind.type) = Γ.map Kind.type := by
    simp only [closeCtx, List.map_map]
    exact List.map_congr_left fun k _ => k.type_close _
  rw [ctx] at h
  obtain ⟨k, found, rfl⟩ := lookup_kind h
  rw [closedValues_at ρ found, k.type_subst]
  exact (goal_families N).quote_typed _ _

/-- **a translated term at closed values is convertible to the closed term of its value.** -/
theorem Term.value (N : Nat) {Γ : List Kind} (ρ : Values Γ) {k : Kind} (t : Term Γ k) :
    Judg (goal N) [] (.equal ((t.tm.close (into N)).subst (closedValues ρ))
      (k.quote (t.eval (standard N) ρ)) k.type) := by
  have nat := goal_families N
  induction t with
  | var i found =>
    rw [show ((Term.var i found).tm.close (into N)).subst (closedValues ρ) = closedValues ρ i from
        rfl,
      closedValues_at ρ found]
    exact .reflexive (nat.quote_typed _ _)
  | star => exact .reflexive (nat.star_typed _)
  | yes => exact .reflexive (boolRules nat.numbers.booleans _).2.1
  | no => exact .reflexive (boolRules nat.numbers.booleans _).2.2
  | zero => exact .reflexive (nat.numbers.zero _)
  | succ n ih =>
    exact .conCong (F := LambdaP.Full.Computation.naturals)
      (C := ⟨[.recursive true [] 0 .nil], .nil⟩) nat.numbers.numbers rfl rfl .nilEq
      (.consEq ih .nilEq) (nat.numbers.type _)
  | lz => exact .reflexive (nat.lz_typed _)
  | ls g ih => exact nat.ls_equal ih
  | force g u ihg ihu =>
    exact .trans (.appCong (B := lazyType) ihg ihu) (nat.force_quote _ _)
  | nonstandard =>
    have closed : (levelAt N (N + 1)).Scoped 0 :=
      ((level_value N (N + 1) []).ends (goal_ordered N).checked .nil).1.scoped
    change Judg (goal N) [] (.equal (((into N).name 1).subst _) _ _)
    rw [into_partial, closed_subst closed]
    exact level_value N (N + 1) []
  | test n a ihn iha =>
    change Judg (goal N) [] (.equal (.app true (.app true (((into N).name 0).subst _) _) _) _ _)
    rw [into_test]
    exact .trans (nat.test_equal (goal_defined N) ihn iha) (nat.test_quote (goal_defined N) _ _)

/-- **every finite part has an interpretation in the standard sets.** -/
theorem finite_standard (N : Nat) :
    ∃ I : Interpretation, I.Validates (Judge strict base (omega N)) := by
  have un := goal_unrolled N
  have nat := goal_families N
  have sig := goal_ordered N
  have finish : ∀ {Γ : List Kind} {k : Kind} (a b : Term Γ k) (ρ : Values Γ),
      Judg (goal N) [] (.equal ((a.tm.close (into N)).subst (closedValues ρ))
        ((b.tm.close (into N)).subst (closedValues ρ)) k.type) →
      a.eval (standard N) ρ = b.eval (standard N) ρ := fun a b ρ eq =>
    nat.quote_inj (goal_defined N) sig.kernel
      (.trans (.symm (a.value N ρ)) (.trans eq (b.value N ρ)))
  refine ⟨standard N, ?_, ?_⟩
  · intro Γ k a b d ρ
    have out := (un.translates.judg d).subst (closedValues_typed N ρ)
    simp only [Form.close, Form.subst, k.type_close, k.type_subst] at out
    exact finish a b ρ out
  · intro Γ k a b p d ρ
    have out := (un.translates.judg d).subst (closedValues_typed N ρ)
    simp only [Form.close, Form.subst, Tm.close, Tm.subst, k.type_close, k.type_subst] at out
    have rel := Interprets.term
      (sig.model ⟨fun _ => none, fun _ _ => none, fun _ => .unit⟩) out
    exact finish a b ρ (rel.proof sig).1.checked.equal

end LambdaP.Full.Stages.LazyNat
