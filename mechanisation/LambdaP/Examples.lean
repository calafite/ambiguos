/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-22
-/
import LambdaP.Simulation
import LambdaP.Sharing
import LambdaP.Run
import LambdaP.Realisability

/-!
# Examples

The thunked natural number with the paper's step counts, the failure of the
shared unfolding count as a depth bound, and tightness of the unshared bound.
-/

namespace LambdaP

/-- the constructor `False`. -/
def falseE : Expr := .con 0 .nil

/-- the constructor `True`. -/
def trueE : Expr := .con 1 .nil

/-- a numeral as an expression. -/
def natE : Nat → Expr
  | 0 => .con 0 .nil
  | n + 1 => .con 1 (.pair (natE n) .nil)

/-- a reference to the thunked number, partial constant zero. -/
def thunkE : Expr := .glob (.part 0)

/-- recursion on the numeral, forcing one thunk per successor. -/
def atLeastBody : Expr :=
  .lam (.lam
    (.case (.var 1)
      (.alt 0 trueE
      (.alt 1
        (.case (.var 1)
          (.alt 0 falseE
          (.alt 1 (.app (.app (.glob (.total 0)) (.var 1)) (.app (.var 0) .unit))
          .noalt)))
      .noalt))))

/-- the signature of the thunked natural number. the body returns a successor
whose field is the constant itself; the witness returns zero. -/
def lazy : Program where
  totals d := if d = 0 then some atLeastBody else none
  bodies p := if p = 0 then some (.lam (.con 1 (.pair thunkE .nil))) else none
  witnesses p := if p = 0 then some (.lam (.con 0 .nil)) else none
  block _ := 0
  delta _ _ := none
  higher _ := .trap

/-- the test that the thunked number is at least three. -/
def testThree : Expr :=
  .app (.app (.glob (.total 0)) (natE 3)) (.app thunkE .unit)

/-- the paper's figures: twenty eight steps and five partial unfoldings. -/
theorem lazy_counts : eval lazy.source 100 .nil testThree = some (.con 1 .nil, 28, 5) := by
  decide

/-- at unrolling depth one the same test returns false. -/
theorem lazy_shallow :
    (eval (lazy.target 1 false) 100 .nil (testThree.unroll fun _ => 1)).map (·.1) =
      some (.con 0 .nil) := by
  decide

/-- at depth three the test already succeeds, below the unfolding count. -/
theorem lazy_three :
    (eval (lazy.target 3 false) 100 .nil (testThree.unroll fun _ => 3)).map (·.1) =
      some (.con 1 .nil) := by
  decide

/-- the sharing runtime passes the test with one partial unfolding. -/
theorem lazy_shared :
    ∃ cache, Shared lazy.source (fun _ => none) .nil testThree cache 1 (.con 1 .nil) := by
  have computed : (seval lazy.source 100 (fun _ => none) .nil testThree).map
      (fun result => (result.1, result.2.2)) = some (.con 1 .nil, 1) := by
    decide
  cases ran : seval lazy.source 100 (fun _ => none) .nil testThree with
  | none => rw [ran] at computed; cases computed
  | some result =>
      obtain ⟨value, cache, count⟩ := result
      rw [ran] at computed
      cases computed
      exact ⟨cache, seval_sound _ _ _ _ _ _ _ _ ran⟩

/-- **the shared unfolding count is not a depth bound.** the shared run of the
test performs one partial unfolding and returns true, while the unrolling at
depth one returns false. -/
theorem shared_count_unsound :
    (∃ cache, Shared lazy.source (fun _ => none) .nil testThree cache 1 (.con 1 .nil)) ∧
      ∀ s u v, Eval (lazy.target 1 false) .nil (testThree.unroll fun _ => 1) s u v →
        v = .con 0 .nil := by
  refine ⟨lazy_shared, fun s u v run => ?_⟩
  have computed := lazy_shallow
  cases ran : eval (lazy.target 1 false) 100 .nil (testThree.unroll fun _ => 1) with
  | none => rw [ran] at computed; cases computed
  | some result =>
      obtain ⟨value, steps, count⟩ := result
      rw [ran] at computed
      cases computed
      exact ((eval_sound _ _ _ _ _ _ _ ran).deterministic run).2.2.symm

/-- the partial test which recurses on a numeral. -/
def countdown : Program where
  totals _ := none
  bodies p :=
    if p = 0 then
      some (.lam (.case (.var 0) (.alt 0 trueE (.alt 1 (.app thunkE (.var 0)) .noalt))))
    else none
  witnesses p := if p = 0 then some (.lam falseE) else none
  block _ := 0
  delta _ _ := none
  higher _ := .trap

/-- the source run of the countdown returns true with one unfolding per call. -/
theorem countdown_source (n : Nat) :
    ∀ env, env.look 0 = some (natV n) →
      ∃ s, Eval countdown.source env (.app thunkE (.var 0)) s (n + 1) (.con 1 .nil) := by
  induction n with
  | zero =>
      intro env found
      have call := Eval.app (run := countdown.source) (env := env) (function := thunkE)
        (argument := .var 0)
        (.glob (name := .part 0) rfl .lam) (.var found)
        (.caseCon (.var rfl) rfl (.con .nil))
      exact ⟨_, by simpa [Name.weight] using call⟩
  | succ n ih =>
      intro env found
      obtain ⟨s, inner⟩ := ih (.pair (natV n) (.pair (natV (n + 1)) .nil)) rfl
      have call := Eval.app (run := countdown.source) (env := env) (function := thunkE)
        (argument := .var 0)
        (.glob (name := .part 0) rfl .lam) (.var found)
        (.caseCon (.var rfl) rfl inner)
      exact ⟨_, by simpa [Name.weight, Nat.add_comm] using call⟩

/-- an unrolling no deeper than the numeral returns false. -/
theorem countdown_target (k : Nat) :
    ∀ depth n env, depth ≤ n → depth ≤ k → env.look 0 = some (natV n) →
      ∃ s, Eval (countdown.target k false) env (.app (.glob (.aux 0 depth)) (.var 0)) s 0
        (.con 0 .nil) := by
  intro depth
  induction depth with
  | zero =>
      intro n env _ _ found
      exact ⟨_, .app (.glob (name := .aux 0 0) rfl .lam) (.var found) (.con .nil)⟩
  | succ depth ih =>
      intro n env deep top found
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨s, inner⟩ := ih m (.pair (natV m) (.pair (natV (m + 1)) .nil))
        (by omega) (by omega) rfl
      have defined : (countdown.target k false).globals (.aux 0 (depth + 1)) =
          some (.lam (.case (.var 0) (.alt 0 trueE
            (.alt 1 (.app (.glob (.aux 0 depth)) (.var 0)) .noalt)))) := by
        simp [Program.target, top, countdown, Program.lower, Expr.unroll, trueE, thunkE]
      exact ⟨_, .app (.glob defined .lam) (.var found) (.caseCon (.var rfl) rfl inner)⟩

/-- **tightness.** for every unfolding count there is a run with that count
which the unrolling one level shallower does not reproduce. -/
theorem depth_tight (n : Nat) :
    ∀ env, env.look 0 = some (natV n) →
      (∃ s, Eval countdown.source env (.app thunkE (.var 0)) s (n + 1) (.con 1 .nil)) ∧
      (∃ s, Eval (countdown.target n false) env (.app (.glob (.aux 0 n)) (.var 0)) s 0
        (.con 0 .nil)) :=
  fun env found =>
    ⟨countdown_source n env found,
      countdown_target n n n env (Nat.le_refl n) (Nat.le_refl n) found⟩

/-- the signature of the introduction: the body returns true and the witness
returns false. -/
def answer : Program where
  totals _ := none
  bodies p := if p = 0 then some trueE else none
  witnesses p := if p = 0 then some falseE else none
  block _ := 0
  delta _ _ := none
  higher _ := .trap

/-- the run fact about `answer` holds of the depth-one unrolling, although the
witness says otherwise. this also shows that the hypotheses of the soundness
theorem are satisfiable. -/
theorem answer_sound : ∃ b : Bool, b = true ∧
    Realises (answer.target 1 false) .nil (.glob (.aux 0 1)) .bool b := by
  have typed : Realises (answer.target 1 false) .nil (.glob (.aux 0 1)) .bool true :=
    realises_global (body := trueE) rfl (realises_bool true)
  have ran : Eval answer.source .nil thunkE 1 1 (.con 1 .nil) :=
    .glob (name := .part 0) (body := trueE) rfl (.con .nil)
  have formed : answer.WellFormed :=
    ⟨fun _ _ _ found => (nomatch found), fun _ => trivial⟩
  exact ⟨true, run_fact_sound formed ran (Nat.le_refl 1) typed, typed⟩

/-- a recursion which returns true by walking down to zero. -/
def walk : Runtime where
  globals name :=
    if name = .total 0 then
      some (.lam (.case (.var 0) (.alt 0 trueE (.alt 1 (.app (.glob (.total 0)) (.var 0)) .noalt))))
    else none
  delta _ _ := none
  higher _ := .trap

/-- the denotation of the walk: it asks its predecessor, down to zero. -/
def walkStep : (n : Nat) → ((m : Nat) → Nat.lt m n → Bool) → Bool
  | 0, _ => true
  | m + 1, previous => previous m (Nat.lt_succ_self m)

/-- the compiled walk, which recurses on the number alone, realises the
well-founded definition whose accessibility proof is erased. -/
theorem walk_realises :
    Realises walk .nil (.glob (.total 0))
      (.pi walk .nat fun x => .pi0 fun _ : Acc Nat.lt x => .bool) (accFix walkStep) := by
  refine realises_wellFounded (A := .nat) (r := Nat.lt) (C := fun _ => .bool)
    walkStep rfl (fun x previous calls value good => ?_) .nil
  have shape : value = natV x := good
  subst shape
  have test : Realises walk (.pair (natV x) .nil) (.var 0) .nat x := realises_var rfl rfl
  intro steps unfoldings result ran
  cases x with
  | zero =>
      cases ran with
      | caseCon ranScrutinee chosen ranBranch =>
          have found := test _ _ _ ranScrutinee
          cases found
          simp [Expr.select] at chosen
          subst chosen
          exact realises_bool true _ _ _ ranBranch
      | caseLit ranScrutinee _ _ => exact nomatch test _ _ _ ranScrutinee
  | succ m =>
      cases ran with
      | caseCon ranScrutinee chosen ranBranch =>
          have found := test _ _ _ ranScrutinee
          cases found
          simp [Expr.select] at chosen
          subst chosen
          exact calls m (Nat.lt_succ_self m) _ (.var 0) (realises_var (A := .nat) rfl rfl)
            _ _ _ ranBranch
      | caseLit ranScrutinee _ _ => exact nomatch test _ _ _ ranScrutinee

end LambdaP
