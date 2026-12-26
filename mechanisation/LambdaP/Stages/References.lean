/-
author: Walter Linhares
created: 2026-12-25
modified: 2026-12-25
-/

import LambdaP.Stages.Tight
import LambdaP.References

/-!
# counting the references of a sharing run does not bound the depth

a block has two partial constants from the natural numbers to the booleans, both with the constant
function `False` as witness. the body of the first constant is the second constant. the body of the
second constant is `True` at zero and the first constant at the predecessor of a successor. a run
fact says that the first constant is `True` at one. its sharing run refers to the two constants
three times, and the translation of the fact at depth three is false.

the block is the case of two constants of a chain. in a chain of `d` constants each constant but the
last is an alias of the next one, and the last one tests its argument and calls the first. the run
at `n` makes `d + n` references when values are shared and `d * (n + 1)` unfoldings when they are
not, and the translation is true exactly from that depth on. so no constant multiple of the number
of references is a bound.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

/-! ## the translation of a run fact at one depth -/

/-- the statement of a run fact: its boolean is `True`. -/
abbrev claim (b : Tm) : Tm := .id boolType b truth

/-- **the translation of a run fact is false at a depth**: the pure target proves the negation of
the translated equation. the translated boolean is convertible to `False` there, and no term proves
the translated equation. -/
structure FalseAt (B : Base) (r : Stages) (b : Tm) (k : Nat) : Prop where
  value : Judg (uniformTarget B k r).sig [] (.equal (b.close (uniform k r)) falsity boolType)
  refuted : ∃ f, Judg (uniformTarget B k r).sig []
    (.typed f (.pi true ((claim b).close (uniform k r)) .void))
  unproved : ∀ q, ¬ Judg (uniformTarget B k r).sig [] (.typed q ((claim b).close (uniform k r)))

/-- **the translation of a run fact is true at a depth**: the translated boolean is convertible to
`True`, and reflexivity proves the translated equation. -/
structure TrueAt (B : Base) (r : Stages) (b : Tm) (k : Nat) : Prop where
  value : Judg (uniformTarget B k r).sig [] (.equal (b.close (uniform k r)) truth boolType)
  proved : Judg (uniformTarget B k r).sig [] (.typed reflTrue ((claim b).close (uniform k r)))

/-- the value `False` refutes the translated equation, in a signature without run facts. -/
theorem FalseAt.of_value {B : Base} {r : Stages} {b : Tm} {k : Nat} (wf : WellFormed strict B r)
    (none : NoFacts r)
    (value : Judg (uniformTarget B k r).sig [] (.equal (b.close (uniform k r)) falsity boolType)) :
    FalseAt B r b k := by
  have un : Unrolled strictRun B (fun _ => k) r :=
    WellFormed.unrolled (run := strictRun) wf none.justified
  have found := un.defines.extends.families wf.formed.booleans
  obtain ⟨bool, yes, _⟩ := wf.formed.bool un.defines.extends []
  have negation : Judg (uniformTarget B k r).sig []
      (.typed refute (.pi true ((claim b).close (uniform k r)) .void)) :=
    .conv (refute_typed found) (.piCong (.idCong (.reflexive bool) (.symm value) (.reflexive yes))
      (.reflexive .void))
  refine ⟨value, ⟨refute, negation⟩, fun q proof => ?_⟩
  obtain ⟨w, dw⟩ := un.defines.conservative wf.formed.pure.ordered ⟨0, .void⟩
    (Judg.app (B := .void) negation proof)
  exact (wf.formed.pureTheorem _ .base).kernel.consistent dw

/-- the value `True` proves the translated equation, in a signature without run facts. -/
theorem TrueAt.of_value {B : Base} {r : Stages} {b : Tm} {k : Nat} (wf : WellFormed strict B r)
    (none : NoFacts r)
    (value : Judg (uniformTarget B k r).sig [] (.equal (b.close (uniform k r)) truth boolType)) :
    TrueAt B r b k :=
  have un : Unrolled strictRun B (fun _ => k) r :=
    WellFormed.unrolled (run := strictRun) wf none.justified
  ⟨value, wf.formed.justify un.defines.extends value⟩

/-- **the sharing run of a boolean makes a given number of references** to partial constants, some
of which are unfoldings: the run of its erased code from the empty table returns `True` with these
two numbers, and it is the only such run. -/
def Refers (B : Base) (r : Stages) (b : Tm) (unfoldings references : Nat) : Prop :=
  ∃ e, sourceCode B r b = some e ∧
    MakesReferences (machine B r) e unfoldings references trueValue

namespace References

open LambdaP.Full.Stages.Tight

/-! ## the chain -/

/-- one constant of a chain of `d`: an alias of the next constant, or for the last one the test
which calls the first constant at the predecessor. the witness is the constant function `False`. -/
def link (d i : Nat) : Partial :=
  ⟨i, testType, walkWitness, if i + 1 < d then .const (i + 1) else walkBody (.const 0)⟩

/-- the block of `d` constants. -/
def chain (d : Nat) : List Partial := (List.range d).map (link d)

/-- the signature with the block and no run fact. -/
def links (d : Nat) : Stages := [.partials (chain d)]

variable {d i n k : Nat}

/-- a constant of the chain is found by its number. -/
theorem chain_member (small : i < d) : member (chain d) i = some (link d i) := by
  have found : (List.range d).find? (fun j => j == i) = some i :=
    List.find?_range_eq_some.2 ⟨by simp, by simpa using small, by intro j lt; simp; omega⟩
  unfold member chain
  rw [List.find?_map]
  exact (congrArg (Option.map (link d)) found)

/-- a constant of the chain is a partial constant of the signature. -/
theorem links_opaque (small : i < d) : opaques (links d) i = some (link d i) := by
  simp [links, opaques, chain_member small]

/-- a constant of the chain is a test. -/
theorem link_typed (small : i < d) (Γ : Ctx) :
    Judge strict base (links d) Γ (.typed (.const i) testType) :=
  .partialConst (d := link d i) (links_opaque small)

/-- the runtime name of a constant of the chain. -/
theorem link_name (small : i < d) : runtimeName (links d) i = .part i := by
  simp [runtimeName, links_opaque small]

/-- the code of an alias is the next constant. -/
theorem alias_code (more : i + 1 < d) :
    (machine base (links d)).globals (.part i) = some (.glob (.part (i + 1))) := by
  show (match member (chain d) i with
    | some c => sourceCode base (links d) c.body
    | none => partialCode base [] i) = _
  rw [chain_member (by omega)]
  simp only [link, ite_eq_left more, sourceCode, eraseWith, link_name more]

/-- the code of the test under its binder. -/
def testCode : Expr :=
  .case (.var 0) (.alt (tag 1 0 0) (.con (tag 0 0 1) .nil)
    (.alt (tag 1 0 1) (.app (.glob (.part 0)) (.var 0)) .noalt))

/-- the code of the body of the last constant. -/
theorem body_code (pos : 0 < d) :
    sourceCode base (links d) (walkBody (.const 0)) = some (.lam testCode) := by
  have any : ∀ names : Nat → Name,
      eraseWith (load base (links d)).sig names .openVars .term (walkBody (.const 0)) =
        some (.lam (.case (.var 0) (.alt (tag 1 0 0) (.con (tag 0 0 1) .nil)
          (.alt (tag 1 0 1) (.app (.glob (names 0)) (.var 0)) .noalt)))) := fun _ => rfl
  rw [sourceCode, any, link_name pos]
  rfl

/-- the code of the last constant is the test. -/
theorem last_code (last : i + 1 = d) :
    (machine base (links d)).globals (.part i) = some (.lam testCode) := by
  show (match member (chain d) i with
    | some c => sourceCode base (links d) c.body
    | none => partialCode base [] i) = _
  rw [chain_member (by omega)]
  simp only [link, ite_eq_right (show ¬ i + 1 < d by omega)]
  exact body_code (by omega)

/-- **the chain is well-formed.** -/
theorem links_formed (d : Nat) : WellFormed strict base (links d) := by
  have nat := naturals_in []
  have nat' := naturals_in (links d)
  have names : (chain d).map Partial.name = List.range d := by
    simp [chain, List.map_map, Function.comp_def, link]
  refine .partials (.base formed) (names ▸ List.nodup_range) ?_ ?_ ?_ ?_ <;> intro c m <;>
    obtain ⟨i, small, rfl⟩ := List.mem_map.1 m <;> have small := List.mem_range.1 small
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, (nat.test []).source rfl⟩, (Judg.lam (nat.type []) (nat.bool _)
      (boolRules nat.booleans _).2.2).source rfl⟩
  · show Judge strict base (links d) [] (.typed (link d i).body testType)
    by_cases more : i + 1 < d
    · simp only [link, ite_eq_left more]
      exact link_typed more []
    · simp only [link, ite_eq_right more]
      exact .lam ((nat'.type _).source rfl) ((nat'.bool _).source rfl)
        (case_source (link_typed (by omega)) [])
  · refine ⟨⟨by simp [link, Erasable], rfl⟩, ?_⟩
    show Runnable base (links d) (link d i).body
    by_cases more : i + 1 < d
    · simp only [link, ite_eq_left more]
      exact ⟨by simp [Erasable], rfl⟩
    · simp only [link, ite_eq_right more]
      exact ⟨by simp [Erasable, Tm.shift, Tm.rename], by rw [body_code (by omega)]; rfl⟩

/-- the chain has no run fact. -/
theorem links_facts (d : Nat) : NoFacts (links d) := by
  intro _ _ _ _ f
  cases f with
  | there f => cases f

/-- the first constant at a numeral is a boolean. -/
theorem check_links (pos : 0 < d) (n : Nat) :
    Judge strict base (links d) [] (.typed (check n) boolType) :=
  Judge.app (link_typed pos []) (((naturals_in (links d)).numeral [] n).source rfl)

/-- the code of the first constant at a numeral. -/
theorem check_code (pos : 0 < d) (n : Nat) :
    sourceCode base (links d) (check n) = some (.app (.glob (.part 0)) (natCode n)) := by
  have code := numeral_code (links d) n
  unfold sourceCode at code ⊢
  simp only [eraseWith, code, link_name pos]
  rfl

/-! ## the unshared run -/

/-- the value of every constant of the chain. -/
def testValue : Val := .clos .nil testCode

/-- a constant of the chain unfolds itself and every constant after it. -/
theorem link_runs (m : Nat) : ∀ {i : Nat} (env : Val), i + m + 1 = d →
    Eval (machine base (links d)) env (.glob (.part i)) (m + 1) (m + 1) testValue := by
  induction m with
  | zero => exact fun _ last => .glob (name := .part _) (s := 0) (u := 0) (last_code last) .lam
  | succ m ih =>
    exact fun _ eq => .glob (name := .part _) (alias_code (by omega)) (ih _ (by omega))

/-- the run of the first constant at `n` unfolds the whole chain at each of its `n + 1` calls. -/
theorem call_runs (pos : 0 < d) (n : Nat) : ∀ (env : Val) (arg : Expr),
    Eval (machine base (links d)) env arg 0 0 (natValue n) →
    Eval (machine base (links d)) env (.app (.glob (.part 0)) arg) ((d + 2) * (n + 1))
      (d * (n + 1)) trueValue := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  induction n with
  | zero =>
    intro env arg da
    have out := Eval.app (s₂ := 0) (u₂ := 0) (link_runs (i := 0) m env (by omega)) da
      (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl (.con .nil))
    rw [Nat.zero_add, Nat.mul_one, Nat.mul_one]
    exact out
  | succ n ih =>
    intro env arg da
    have inner := ih (.pair (natValue n) (.pair (natValue (n + 1)) .nil)) (.var 0) (.var rfl)
    have out := Eval.app (s₂ := 0) (u₂ := 0) (link_runs (i := 0) m env (by omega)) da
      (.caseCon (s₁ := 0) (u₁ := 0) (.var rfl) rfl inner)
    have steps : m + 1 + 0 + (0 + (m + 1 + 2) * (n + 1) + 1) + 1 = (m + 1 + 2) * (n + 1 + 1) := by
      rw [Nat.mul_succ (m + 1 + 2) (n + 1)]; omega
    have unfoldings : m + 1 + 0 + (0 + (m + 1) * (n + 1)) = (m + 1) * (n + 1 + 1) := by
      rw [Nat.mul_succ (m + 1) (n + 1)]; omega
    rw [steps, unfoldings] at out
    exact out

/-- **the unshared run at `n` has `d * (n + 1)` partial unfoldings.** -/
theorem check_runs (pos : 0 < d) (n : Nat) : Succeeds strict base (links d) (check n)
    ((d + 2) * (n + 1)) ((d + 2) * (n + 1)) (d * (n + 1)) :=
  ⟨_, check_code pos n, call_runs pos n _ _ (numeral_runs _ _ n), Nat.le_refl _⟩

/-! ## the sharing run -/

/-- a numeral makes no reference. -/
theorem numeral_refers (run : Runtime) (c : Cache) (env : Val) (n : Nat) :
    Referenced run c env (natCode n) c 0 0 (natValue n) := by
  induction n with
  | zero => exact .con .nil
  | succ n ih => exact .con (.pair ih .nil)

/-- the first reference to a constant of the chain refers to it and to every constant after it, and
leaves its value in the table. -/
theorem link_refers (m : Nat) : ∀ {i : Nat} (env : Val), i + m + 1 = d →
    ∃ c, Referenced (machine base (links d)) (fun _ => none) env (.glob (.part i)) c (m + 1) (m + 1)
      testValue ∧ c (.part i) = some testValue := by
  induction m with
  | zero =>
    exact fun _ last => ⟨_, .miss (name := .part _) (u := 0) (n := 0) rfl (last_code last) .lam,
      by simp [Cache.set]⟩
  | succ m ih =>
    intro i env eq
    obtain ⟨c, ran, _⟩ := ih (i := i + 1) .nil (by omega)
    exact ⟨_, .miss (name := .part i) rfl (alias_code (by omega)) ran, by simp [Cache.set]⟩

/-- when the table has the value of the first constant, a call at `n` refers to it once for each of
the `n + 1` calls and unfolds nothing. -/
theorem later_refers {c : Cache} (known : c (.part 0) = some testValue) (n : Nat) :
    ∀ (env : Val) (arg : Expr),
      Referenced (machine base (links d)) c env arg c 0 0 (natValue n) →
      Referenced (machine base (links d)) c env (.app (.glob (.part 0)) arg) c 0 (n + 1)
        trueValue := by
  induction n with
  | zero =>
    exact fun _ _ da => .app (n₁ := 1) (n₂ := 0) (n₃ := 0) (.hit known) da
      (.caseCon (n₁ := 0) (n₂ := 0) (.var rfl) rfl (.con .nil))
  | succ n ih =>
    intro env arg da
    have inner := ih (.pair (natValue n) (.pair (natValue (n + 1)) .nil)) (.var 0) (.var rfl)
    have out := Referenced.app (n₁ := 1) (n₂ := 0) (.hit known) da
      (.caseCon (n₁ := 0) (.var rfl) rfl inner)
    have references : 1 + 0 + (0 + (n + 1)) = n + 1 + 1 := by omega
    rw [references] at out
    exact out

/-- **the sharing run at `n` makes `d + n` references to partial constants**: one to each constant,
and one to the first constant at each successor, which is found in the table. it has `d`
unfoldings. -/
theorem check_shares (pos : 0 < d) (n : Nat) : ∃ c,
    Referenced (machine base (links d)) (fun _ => none) .nil (.app (.glob (.part 0)) (natCode n)) c
      d (d + n) trueValue := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c, ran, known⟩ := link_refers (d := m + 1) m (i := 0) .nil (by omega)
  cases n with
  | zero =>
    exact ⟨c, .app (u₂ := 0) (n₂ := 0) (u₃ := 0) (n₃ := 0) ran (numeral_refers _ _ _ 0)
      (.caseCon (u₁ := 0) (n₁ := 0) (u₂ := 0) (n₂ := 0) (.var rfl) rfl (.con .nil))⟩
  | succ n =>
    have inner := later_refers (d := m + 1) known n (.pair (natValue n)
      (.pair (natValue (n + 1)) .nil)) (.var 0) (.var rfl)
    have out := Referenced.app (u₂ := 0) (n₂ := 0) ran (numeral_refers _ _ _ (n + 1))
      (.caseCon (u₁ := 0) (n₁ := 0) (.var rfl) rfl inner)
    have references : m + 1 + 0 + (0 + (n + 1)) = m + 1 + (n + 1) := by omega
    rw [references] at out
    exact ⟨c, out⟩

/-- the sharing run of the first constant at `n` makes `d + n` references, of which `d` are
unfoldings and `n` are found in the table. -/
theorem check_refers (pos : 0 < d) (n : Nat) : Refers base (links d) (check n) d (d + n) :=
  have ⟨_, ran⟩ := check_shares pos n
  ⟨_, check_code pos n, ran.makes⟩

/-! ## the unrollings -/

/-- the pure target of the chain. -/
abbrev linksTarget (d k : Nat) : Signature := (uniformTarget base k (links d)).sig

/-- the unrolling of a constant of the chain at a depth. -/
abbrev linkAt (d k j i : Nat) : Tm := unroll (uniform k []) (chain d) j i

/-- the target has the two families. -/
theorem links_naturals (d k : Nat) : Naturals (linksTarget d k) := ⟨rfl, rfl⟩

/-- the unrolling at depth zero is the witness. -/
theorem link_zero (small : i < d) : linkAt d k 0 i = walkWitness := by
  simp only [unroll, chain_member small, Option.map_some, Option.getD_some, link]
  rfl

/-- the unrolling of an alias is the unrolling of the next constant one level below. -/
theorem link_alias (more : i + 1 < d) (j : Nat) : linkAt d k (j + 1) i = linkAt d k j (i + 1) := by
  simp only [unroll, chain_member (show i < d by omega), Option.map_some, Option.getD_some, link,
    ite_eq_left more, Tm.close, Closing.extend, chain_member more, Option.isSome_some, ite_true]

/-- the unrolling of the last constant is the test over the unrolling of the first constant one
level below, which is closed. -/
theorem link_last (last : i + 1 = d) (j : Nat) (closed : (linkAt d k j 0).Scoped 0) :
    linkAt d k (j + 1) i = walkBody (linkAt d k j 0) := by
  have same : (linkAt d k j 0).shift = linkAt d k j 0 := closed_rename closed _
  have name : ((uniform k []).extend (chain d) (linkAt d k j)).name 0 = linkAt d k j 0 := by
    simp only [Closing.extend, chain_member (show 0 < d by omega), Option.isSome_some, ite_true]
  have body : (walkBody (.const 0)).close ((uniform k []).extend (chain d) (linkAt d k j)) =
      .lam true natType (.split 1 0 .nil (.cons motive .nil) (.cons truth (.cons
        (.lam true natType (.lam true boolType (.app true
          (((uniform k []).extend (chain d) (linkAt d k j)).name 0) (.var 1)))) .nil)) .nil
            (.var 0)) := rfl
  simp only [unroll, chain_member (show i < d by omega), Option.map_some, Option.getD_some, link,
    ite_eq_right (show ¬ i + 1 < d by omega)]
  rw [body, name]
  simp only [walkBody, caseOf, clause, same]

/-- every unrolling of a constant of the chain is a test. -/
theorem link_at (d k j : Nat) : ∀ {i : Nat}, i < d →
    Judg (linksTarget d k) [] (.typed (linkAt d k j i) testType) := by
  have nat := links_naturals d k
  induction j with
  | zero =>
    intro i small
    rw [link_zero small]
    exact .lam (nat.type _) (nat.bool _) (boolRules nat.booleans _).2.2
  | succ j ih =>
    intro i small
    by_cases more : i + 1 < d
    · rw [link_alias more]
      exact ih more
    · have first := ih (i := 0) (by omega)
      rw [link_last (by omega) j first.scoped]
      exact .lam (nat.type _) (nat.bool _) (body_typed nat first)

/-- **the unrolling of constant `i` at depth `j` is `True` at `n` exactly when `j` is at least
`(d - i) + d * n`**, and is `False` otherwise. a call passes the constants from `i` on, and then the
whole chain once for each successor. -/
theorem link_value (d k j : Nat) : ∀ {i : Nat}, i < d → ∀ n, Judg (linksTarget d k) []
    (.equal (.app true (linkAt d k j i) (numeral n))
      (if d - i + d * n ≤ j then truth else falsity) boolType) := by
  have nat := links_naturals d k
  induction j with
  | zero =>
    intro i small n
    rw [link_zero small, ite_eq_right (by omega)]
    exact .beta (B := boolType) (nat.type _) (nat.bool _) (boolRules nat.booleans _).2.2
      (nat.numeral _ n)
  | succ j ih =>
    intro i small n
    by_cases more : i + 1 < d
    · have out := ih more n
      rw [link_alias more]
      by_cases deep : d - (i + 1) + d * n ≤ j
      · rw [ite_eq_left deep] at out
        rwa [ite_eq_left (by omega)]
      · rw [ite_eq_right deep] at out
        rwa [ite_eq_right (by omega)]
    · have pos : 0 < d := by omega
      have first := link_at d k j pos
      rw [link_last (by omega) j first.scoped]
      refine .trans (body_value nat first n) ?_
      cases n with
      | zero =>
        rw [ite_eq_left (by omega)]
        exact nat.case_zero first
      | succ n =>
        refine .trans (nat.case_succ first n) ?_
        have out := ih pos n
        have grow : d * (n + 1) = d * n + d := Nat.mul_succ d n
        by_cases deep : d - 0 + d * n ≤ j
        · rw [ite_eq_left deep] at out
          rwa [ite_eq_left (by omega)]
        · rw [ite_eq_right deep] at out
          rwa [ite_eq_right (by omega)]

/-- the translation of the boolean of the fact at a depth. -/
theorem links_close (pos : 0 < d) (k n : Nat) :
    (check n).close (uniform k (links d)) = .app true (linkAt d k k 0) (numeral n) := by
  have name : (uniform k (links d)).name 0 = linkAt d k k 0 := by
    show ((uniform k []).extend (chain d) (linkAt d k k)).name 0 = _
    simp only [Closing.extend, chain_member pos, Option.isSome_some, ite_true]
  simp only [Tm.close, numeral_close, name]

/-- **the translation is true exactly from depth `d * (n + 1)` on**, and false below. -/
theorem links_depth (pos : 0 < d) (n k : Nat) :
    (d * (n + 1) ≤ k → TrueAt base (links d) (check n) k) ∧
      (k < d * (n + 1) → FalseAt base (links d) (check n) k) := by
  have out := link_value d k k pos n
  rw [← links_close pos k n] at out
  have grow : d * (n + 1) = d * n + d := Nat.mul_succ d n
  constructor
  · intro deep
    rw [ite_eq_left (by omega)] at out
    exact .of_value (links_formed d) (links_facts d) out
  · intro shallow
    rw [ite_eq_right (by omega)] at out
    exact .of_value (links_formed d) (links_facts d) out

/-! ## the run facts -/

/-- the cost of the unshared run, which is the budget of the fact. -/
abbrev cost (d n : Nat) : Nat := (d + 2) * (n + 1)

/-- the signature with the run fact at `n` is well-formed. -/
theorem fact_formed (pos : 0 < d) (n : Nat) :
    WellFormed strict base (.fact (check n) (cost d n) :: links d) :=
  .fact (links_formed d) (check_links pos n) (by simp [Tm.Scoped, numeral_scoped])
    (by simp [Erasable, numeral_erasable]) (check_runs pos n)

/-- the run proof has the statement of the fact as its type. -/
theorem fact_proof (pos : 0 < d) (n : Nat) :
    Judge strict base (.fact (check n) (cost d n) :: links d) []
      (.typed (.byRun 1) (claim (check n))) :=
  have ⟨_, code, run, small⟩ := check_runs pos n
  .byRun .here (check_links pos n) (by simp [Tm.Scoped, numeral_scoped]) code run small

/-- **the remark after the proposition.** with `d - 1` aliases in front of the test, the sharing run
at `n` makes `d + n` references, `n` of them found in the table. the unshared run has `d * (n + 1)`
unfoldings, and the translation is true exactly from that depth on. -/
theorem alias_counts (d n : Nat) (pos : 1 ≤ d) :
    WellFormed strict base (.fact (check n) (cost d n) :: links d) ∧
      Refers base (links d) (check n) d (d + n) ∧
      Succeeds strict base (links d) (check n) (cost d n) (cost d n) (d * (n + 1)) ∧
      ∀ k, (d * (n + 1) ≤ k → TrueAt base (links d) (check n) k) ∧
        (k < d * (n + 1) → FalseAt base (links d) (check n) k) :=
  ⟨fact_formed pos n, check_refers pos n, check_runs pos n, links_depth pos n⟩

/-- **no constant multiple of the number of references is a bound.** for every factor there is a
well-formed signature with one run fact whose translation is false at the depth which is that
multiple of the references of its sharing run. -/
theorem no_multiple_bounds (factor : Nat) :
    ∃ (r : Stages) (b : Tm) (budget unfoldings references : Nat),
      WellFormed strict base (.fact b budget :: r) ∧ NoFacts r ∧
        Refers base r b unfoldings references ∧ FalseAt base r b (factor * references) := by
  have large : factor * (2 * factor + 1 + (2 * factor + 1)) <
      (2 * factor + 1) * (2 * factor + 1 + 1) := by
    have a : factor * (2 * factor + 1 + (2 * factor + 1)) = 2 * factor * (2 * factor + 1) := by
      rw [← Nat.two_mul, Nat.mul_left_comm, Nat.mul_assoc]
    have b : (2 * factor + 1) * (2 * factor + 1 + 1) =
        2 * factor * (2 * factor + 1) + (2 * factor + 1) + (2 * factor + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]
    omega
  exact ⟨links (2 * factor + 1), check (2 * factor + 1), _, _, _, fact_formed (by omega) _,
    links_facts _, check_refers (by omega) _, (links_depth (by omega) _ _).2 large⟩

/-! ## the proposition -/

/-- the first partial constant of the proposition. -/
abbrev p : Tm := .const 0

/-- the second partial constant of the proposition. -/
abbrev q : Tm := .const 1

/-- the block of the proposition: the body of `p` is `q`, and the body of `q` is `True` at zero and
`p` at the predecessor of a successor. both have the constant function `False` as witness. -/
def pair : Stages :=
  [.partials [⟨0, testType, walkWitness, q⟩, ⟨1, testType, walkWitness, walkBody p⟩]]

/-- the block of the proposition is the chain of two constants. -/
theorem pair_links : pair = links 2 := rfl

/-- the boolean of the run fact: `p` at one. -/
abbrev atOne : Tm := .app true p (succ zero)

/-- **counting references**: the proposition of the paper. the signature with the block and the run
fact that `p` is `True` at one is well-formed, and the rule for run facts gives its proof. the
sharing run of the fact makes three references to partial constants, two unfoldings and one found in
the table, and its translation is false at depth three. the unshared run has four unfoldings, and
the translation is true at depth four. -/
theorem counting_references :
    WellFormed strict base (.fact atOne 8 :: pair) ∧
      Judge strict base (.fact atOne 8 :: pair) [] (.typed (.byRun 1) (claim atOne)) ∧
      Refers base pair atOne 2 3 ∧ FalseAt base pair atOne 3 ∧
      Succeeds strict base pair atOne 8 8 4 ∧ TrueAt base pair atOne 4 := by
  rw [pair_links]
  obtain ⟨formed, refers, runs, depth⟩ := alias_counts 2 1 (by omega)
  exact ⟨formed, fact_proof (d := 2) (by omega) 1, refers, (depth 3).2 (by omega), runs,
    (depth 4).1 (by omega)⟩

end References

end LambdaP.Full.Stages
