/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-25
-/

import LambdaP.Stages.Adequacy
import LambdaP.Full.Computation

/-!
# the bound on the depth is tight

a partial constant walks down a natural number and returns `True` at zero. its witness is the
constant `False`. the run at `n` unfolds the constant `n + 1` times and returns `True`. the
unrolling at depth `j` returns `True` at `n` when `j` is at least `n + 1` and `False` otherwise. so
the interpretation one level below the number of unfoldings gives the wrong boolean.

the body is the one of the paper, a source case: `True` at zero, and the constant at the predecessor
of a successor. it runs as a case on the argument, so a call computes no recursive result, and the
count is one for each call.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.Tight

open LambdaP.Full.PlainExamples
open LambdaP.Full.Computation (naturals)

variable {S : Signature} {Γ : Ctx}

/-! ## the kernel terms -/

/-- the natural numbers, declared after the booleans. -/
abbrev natType : Tm := .data 1 0 .nil .nil

/-- zero. -/
abbrev zero : Tm := .con 1 0 0 .nil .nil

/-- the successor of a natural number. -/
abbrev succ (t : Tm) : Tm := .con 1 0 1 .nil (.cons t .nil)

/-- the numeral of a number. -/
def numeral : Nat → Tm
  | 0 => zero
  | n + 1 => succ (numeral n)

/-- a boolean test on the natural numbers. -/
abbrev testType : Tm := .pi true natType boolType

/-- the motive of the case. -/
abbrev motive : Tm := .lam true natType boolType

/-- the successor clause: it calls the test at the predecessor and ignores the hypothesis. -/
abbrev clause (f : Tm) : Tm :=
  .lam true natType (.lam true boolType (.app true f.shift.shift (.var 1)))

/-- the recursor of the kernel for the case on a natural number. -/
abbrev branch (f t : Tm) : Tm :=
  .elim 1 0 .nil (.cons motive .nil) (.cons truth (.cons (clause f) .nil)) .nil t

/-- the source case on a natural number: `True` at zero, and the test at the predecessor of a
successor. -/
abbrev caseOf (f t : Tm) : Tm :=
  .split 1 0 .nil (.cons motive .nil) (.cons truth (.cons (clause f) .nil)) .nil t

/-- numerals are closed. -/
theorem numeral_scoped (n m : Nat) : (numeral n).Scoped m := by
  induction n with
  | zero => simp [numeral, Tm.Scoped]
  | succ n ih => simp [numeral, Tm.Scoped, ih]

/-- a signature with the booleans and the natural numbers. -/
structure Naturals (S : Signature) : Prop where
  booleans : S.families 0 = some boolFamily
  numbers : S.families 1 = some naturals

namespace Naturals

/-- the natural numbers are a type. -/
theorem type (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed natType (.sort 0)) :=
  (Computation.checked S).form h.numbers rfl .nil .nil

/-- the booleans are a type. -/
theorem bool (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed boolType (.sort 0)) :=
  (boolRules h.booleans Γ).1

/-- tests are a type. -/
theorem test (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed testType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.type Γ) (h.bool _)

/-- zero is a natural number. -/
theorem zero (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed zero natType) :=
  .con (F := naturals) (C := ⟨[], .nil⟩) h.numbers rfl rfl .nil .nil (h.type Γ)

/-- the successor of a natural number is one. -/
theorem succ (h : Naturals S) {t : Tm} (d : Judg S Γ (.typed t natType)) :
    Judg S Γ (.typed (succ t) natType) :=
  .con (F := naturals) (C := ⟨[.recursive true [] 0 .nil], .nil⟩) h.numbers rfl rfl .nil
    (.cons d .nil) (h.type Γ)

/-- numerals are natural numbers. -/
theorem numeral (h : Naturals S) (Γ : Ctx) (n : Nat) :
    Judg S Γ (.typed (numeral n) natType) := by
  induction n with
  | zero => exact h.zero Γ
  | succ n ih => exact h.succ ih

/-- the motive computes to the booleans. -/
theorem at_motive (h : Naturals S) {t : Tm} (d : Judg S Γ (.typed t natType)) :
    Judg S Γ (.equal (.app true motive t) boolType (.sort 0)) :=
  .beta (B := .sort 0) (h.type _) .sort (h.bool _) d

/-- the successor clause is typed. -/
theorem clause (h : Naturals S) {f : Tm} (df : Judg S Γ (.typed f testType)) :
    Judg S Γ (.typed (clause f) (.pi true natType (.pi true boolType boolType))) :=
  .lam (h.type _) (.pi (i := 0) (j := 0) (h.bool _) (h.bool _)) (.lam (h.bool _) (h.bool _)
    (.app (B := boolType) ((df.weaken _).weaken _) (.var (.there .here))))

/-- the methods of the case are typed. -/
theorem methods (h : Naturals S) {f : Tm} (df : Judg S Γ (.typed f testType)) :
    Judg S Γ (.fields (.cons motive .nil) (motiveTele 1 naturals 0 0 naturals.members)
      (Tm.spineSub .nil blank)) ∧
    Judg S Γ (.fields (.cons truth (.cons (Tight.clause f) .nil)) (methodTele 1 naturals)
      (Tm.spineSub (.cons motive .nil) (Tm.spineSub .nil blank))) := by
  have step : Judg S Γ (.typed (Tight.clause f) (.pi true natType
      (.pi true (.app true motive (.var 0)) (.app true motive (Tight.succ (.var 1)))))) :=
    .conv (h.clause df) (.piCong (.reflexive (h.type _)) (.piCong
      (.symm (h.at_motive (.var .here)))
      (.symm (h.at_motive (h.succ (.var (.there .here)))))))
  exact ⟨.cons (.lam (h.type _) .sort (h.bool _)) .nil,
    .cons (.conv (boolRules h.booleans _).2.1 (.symm (h.at_motive (h.zero _)))) (.cons step .nil)⟩

/-- the recursor is a boolean. -/
theorem branch (h : Naturals S) {f t : Tm} (df : Judg S Γ (.typed f testType))
    (dt : Judg S Γ (.typed t natType)) : Judg S Γ (.typed (branch f t) boolType) :=
  .conv (.elim (F := naturals) (l := 0) (motive := motive) h.numbers rfl rfl .nil
    (h.methods df).1 (h.methods df).2 .nil dt) (h.at_motive dt)

/-- the source case is a boolean. -/
theorem case_typed (h : Naturals S) {f t : Tm} (df : Judg S Γ (.typed f testType))
    (dt : Judg S Γ (.typed t natType)) : Judg S Γ (.typed (caseOf f t) boolType) :=
  .conv (.split (F := naturals) (l := 0) (motive := motive) h.numbers rfl rfl .nil
    (h.methods df).1 (h.methods df).2 .nil dt) (h.at_motive dt)

/-- the recursor at zero is `True`. -/
theorem branch_zero (h : Naturals S) {f : Tm} (df : Judg S Γ (.typed f testType)) :
    Judg S Γ (.equal (Tight.branch f Tight.zero) truth boolType) :=
  .iota (F := naturals) (C := ⟨[], .nil⟩) (method := truth) h.numbers rfl rfl rfl trivial trivial
    (h.branch df (h.zero _)) (boolRules h.booleans _).2.1

/-- the recursor at a successor calls the test at the predecessor. -/
theorem branch_succ (h : Naturals S) {f : Tm} (df : Judg S [] (.typed f testType)) (n : Nat) :
    Judg S [] (.equal (Tight.branch f (Tight.succ (Tight.numeral n)))
      (.app true f (Tight.numeral n)) boolType) := by
  have num := h.numeral [] n
  have closed : f.shift = f := closed_rename df.scoped _
  have hyp := h.branch df num
  have first : Judg S [] (.equal (.app true (Tight.clause f) (Tight.numeral n))
      (.lam true boolType (.app true f (Tight.numeral n))) (.pi true boolType boolType)) := by
    have out := Judg.beta (k := true) (B := .pi true boolType boolType) (h.type [])
      (.pi (i := 0) (j := 0) (h.bool _) (h.bool _)) (.lam (h.bool _) (h.bool _)
        (.app (B := boolType) ((df.weaken _).weaken _) (.var (.there .here)))) num
    have inst : (Tm.lam true boolType (.app true f.shift.shift (.var 1))).inst (Tight.numeral n) =
        .lam true boolType (.app true f (Tight.numeral n)) := by
      rw [closed, closed]
      simp [Tm.inst, Tm.subst, Sub.up, Sub.cons, closed_subst df.scoped,
        closed_rename (numeral_scoped n 0)]
    rw [inst] at out
    exact out
  have app : Judg S [] (.typed (.app true (.app true (Tight.clause f) (Tight.numeral n))
      (Tight.branch f (Tight.numeral n))) boolType) :=
    .app (B := boolType) (.app (B := .pi true boolType boolType) (h.clause df) num) hyp
  have reduct : elimReduct 1 naturals ⟨[.recursive true [] 0 .nil], .nil⟩ .nil
      (.cons motive .nil) (.cons truth (.cons (Tight.clause f) .nil))
      (.cons (Tight.numeral n) .nil) (Tight.clause f) =
      .app true (.app true (Tight.clause f) (Tight.numeral n))
        (Tight.branch f (Tight.numeral n)) := by
    show Tm.app true _ (Tm.elim 1 0 .nil (Tm.rename (fun i => i) _) (Tm.rename (fun i => i) _) .nil
      (Tm.rename (fun i => i) _)) = _
    simp only [Tm.rename_id]
    rfl
  have step := Judg.iota (p := .nil) (a := .cons (Tight.numeral n) .nil) (F := naturals)
    (C := ⟨[.recursive true [] 0 .nil], .nil⟩)
    (method := Tight.clause f) h.numbers rfl rfl rfl trivial trivial
    (h.branch df (h.succ num)) (reduct ▸ app)
  rw [reduct] at step
  refine .trans step ?_
  refine .trans (.appCong (B := boolType) first (.reflexive hyp)) ?_
  have wide : Judg S [boolType] (.typed (.app true f (Tight.numeral n)) boolType) := by
    have out : Judg S [boolType] (.typed (.app true f.shift (Tight.numeral n).shift) boolType) :=
      (Judg.app (B := boolType) df num).weaken boolType
    rwa [closed, show (Tight.numeral n).shift = _ from closed_rename (numeral_scoped n 0) _] at out
  have out := Judg.beta (k := true) (B := boolType) (h.bool []) (h.bool _) wide hyp
  simpa [Tm.subst, closed_subst df.scoped, closed_subst (numeral_scoped n 0)] using out

/-- the source case at zero is `True`. -/
theorem case_zero (h : Naturals S) {f : Tm} (df : Judg S Γ (.typed f testType)) :
    Judg S Γ (.equal (caseOf f Tight.zero) truth boolType) :=
  .trans (.splitElim (h.case_typed df (h.zero _)) (h.branch df (h.zero _))) (h.branch_zero df)

/-- the source case at a successor is the test at the predecessor. -/
theorem case_succ (h : Naturals S) {f : Tm} (df : Judg S [] (.typed f testType)) (n : Nat) :
    Judg S [] (.equal (caseOf f (Tight.succ (Tight.numeral n)))
      (.app true f (Tight.numeral n)) boolType) :=
  .trans (.splitElim (h.case_typed df (h.succ (h.numeral _ n)))
    (h.branch df (h.succ (h.numeral _ n)))) (h.branch_succ df n)

end Naturals

/-! ## the signature -/

/-- the base with the booleans and the natural numbers. -/
def base : Base := ⟨⟨signature.family 1 naturals, fun _ => none⟩, fun _ _ => none⟩

/-- the partial constant. -/
abbrev walk : Tm := .const 0

/-- its witness, the constant `False`. -/
abbrev walkWitness : Tm := .lam true natType falsity

/-- its body with a term in place of the constant: `True` at zero, and the term at the predecessor
of a successor. -/
abbrev walkBody (c : Tm) : Tm := .lam true natType (caseOf c (.var 0))

/-- the partial block of one constant. -/
def walkBlock : List Partial := [⟨0, testType, walkWitness, walkBody walk⟩]

/-- the prefix of the run fact. -/
def stages : Stages := [.partials walkBlock]

/-- the boolean of the run fact. -/
abbrev check (n : Nat) : Tm := .app true walk (numeral n)

/-- **the signature with one run fact**: the test at `n`, with its cost as the budget. -/
def tight (n : Nat) : Stages := .fact (check n) (3 * n + 3) :: stages

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := .family (.family .empty rfl (bool_checked _)) rfl (Computation.checked _)
  booleans := rfl
  tables := fun _ _ _ h => by cases h

/-- the two families in every prefix. -/
theorem naturals_in (r : Stages) : Naturals (load base r).sig :=
  ⟨by rw [(load_tables base r).1]; rfl, by rw [(load_tables base r).1]; rfl⟩

/-- the source case over the constant is typed in every signature where the constant is a test. the
typing of a kernel term holds for a test in a context, and the constant is such a test. -/
theorem case_source {r : Stages} (call : ∀ Δ, Judge strict base r Δ (.typed walk testType))
    (Γ : Ctx) : Judge strict base r (natType :: Γ) (.typed (caseOf walk (.var 0)) boolType) := by
  have nat := naturals_in r
  have type : ∀ Δ, Judge strict base r Δ (.typed natType (.sort 0)) :=
    fun Δ => (nat.type Δ).source rfl
  have bool : ∀ Δ, Judge strict base r Δ (.typed boolType (.sort 0)) :=
    fun Δ => (nat.bool Δ).source rfl
  have step : Judge strict base r (natType :: Γ) (.typed (clause walk) (.pi true natType
      (.pi true (.app true motive (.var 0)) (.app true motive (succ (.var 1)))))) := by
    refine .conv (.lam (type _) (.pi (i := 0) (j := 0) (bool _) (bool _)) (.lam (bool _) (bool _)
      (Judge.app (call _) (.var (.there .here))))) (.piCong (.reflexive (type _)) (.piCong
        (.symm ((nat.at_motive (.var .here)).source rfl))
        (.symm ((nat.at_motive (nat.succ (.var (.there .here)))).source rfl))))
  exact .conv (.split (F := naturals) (l := 0) (motive := motive) nat.numbers rfl rfl .nil
    (.cons ((Judg.lam (nat.type _) .sort (nat.bool _)).source rfl) .nil)
    (.cons (.conv ((boolRules nat.booleans _).2.1.source rfl)
      (.symm ((nat.at_motive (nat.zero _)).source rfl))) (.cons step .nil)) .nil (.var .here))
    ((nat.at_motive (.var .here)).source rfl)

/-- the source case over the constant is typed in the scope of the block. -/
theorem body_source (Γ : Ctx) : Judge strict base stages (natType :: Γ)
    (.typed (caseOf walk (.var 0)) boolType) :=
  case_source (fun _ => .partialConst (d := ⟨0, testType, walkWitness, walkBody walk⟩) rfl) Γ

/-- the partial constant is well-formed. -/
theorem stages_formed : WellFormed strict base stages := by
  have nat := naturals_in []
  have nat' := naturals_in stages
  refine .partials (.base formed) (by simp [walkBlock]) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [walkBlock, List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, (nat.test []).source rfl⟩, (Judg.lam (nat.type []) (nat.bool _)
      (boolRules nat.booleans _).2.2).source rfl⟩
  · exact .lam ((nat'.type _).source rfl) ((nat'.bool _).source rfl) (body_source [])
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable, Tm.shift, Tm.rename], rfl⟩⟩

/-- the test is a boolean. -/
theorem check_typed (n : Nat) : Judge strict base stages [] (.typed (check n) boolType) :=
  Judge.app (.partialConst (d := ⟨0, testType, walkWitness, walkBody walk⟩) rfl)
    (((naturals_in stages).numeral [] n).source rfl)

/-! ## the run -/

/-- the value of a numeral. -/
def natValue : Nat → Val
  | 0 => .con (tag 1 0 0) .nil
  | n + 1 => .con (tag 1 0 1) (.pair (natValue n) .nil)

/-- the code of a numeral. -/
def natCode : Nat → Expr
  | 0 => .con (tag 1 0 0) .nil
  | n + 1 => .con (tag 1 0 1) (.pair (natCode n) .nil)

/-- the erasure of a numeral, in every signature over the base. -/
theorem numeral_code (r : Stages) (n : Nat) :
    sourceCode base r (numeral n) = some (natCode n) := by
  have found := (naturals_in r).numbers
  induction n with
  | zero =>
    unfold sourceCode
    simp only [numeral, eraseWith, found, naturals, Option.bind_eq_bind, Option.bind_some,
      List.getElem?_cons_zero, List.map_nil]
    rfl
  | succ n ih =>
    unfold sourceCode at ih ⊢
    simp only [numeral, eraseWith, found, naturals, Option.bind_eq_bind, Option.bind_some,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil, Arg.kept, ih]
    rfl

/-- numerals are erasable. -/
theorem numeral_erasable (S : Signature) (n : Nat) : Erasable S (numeral n) := by
  induction n with
  | zero => simp [numeral, Erasable]
  | succ n ih => simp [numeral, Erasable, ih]

/-- numerals run to their values at no cost. -/
theorem numeral_runs (R : Runtime) (env : Val) (n : Nat) :
    Eval R env (natCode n) 0 0 (natValue n) := by
  induction n with
  | zero => exact .con .nil
  | succ n ih => exact .con (.pair ih .nil)

/-- the runtime body of the partial constant: a case on the argument, with no recursive result. -/
def walkCode : Expr :=
  .lam (.case (.var 0) (.alt (tag 1 0 0) (.con (tag 0 0 1) .nil)
    (.alt (tag 1 0 1) (.app (.glob (.part 0)) (.var 0)) .noalt)))

/-- the compiled partial constant. -/
theorem walk_code : (machine base stages).globals (.part 0) = some walkCode := rfl

/-- **the run at `n`** unfolds the constant `n + 1` times in `3 n + 3` steps, wherever the argument
is a value of the environment or a numeral. -/
theorem walk_runs (n : Nat) : ∀ (env : Val) (arg : Expr),
    Eval (machine base stages) env arg 0 0 (natValue n) →
    Eval (machine base stages) env (.app (.glob (.part 0)) arg) (3 * n + 3) (n + 1) trueValue := by
  induction n with
  | zero =>
    intro env arg d
    exact .app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 0)
      (.glob (name := .part 0) (s := 0) (u := 0) walk_code .lam) d
      (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl (.con .nil))
  | succ n ih =>
    intro env arg d
    have inner := fun env' => ih (.pair (natValue n) env') (.var 0) (.var rfl)
    have out := Eval.app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0)
      (.glob (name := .part 0) (s := 0) (u := 0) walk_code .lam) d
      (.caseCon (s₁ := 0) (u₁ := 0) (.var rfl) rfl (inner _))
    have steps : 1 + 0 + (0 + (3 * n + 3) + 1) + 1 = 3 * (n + 1) + 3 := by omega
    have unfoldings : 1 + 0 + (0 + (n + 1)) = n + 1 + 1 := by omega
    rw [steps, unfoldings] at out
    exact out

/-- the recorded run of the fact. -/
theorem check_runs (n : Nat) :
    Succeeds strict base stages (check n) (3 * n + 3) (3 * n + 3) (n + 1) := by
  refine ⟨.app (.glob (.part 0)) (natCode n), ?_, walk_runs n _ _ (numeral_runs _ _ n),
    Nat.le_refl _⟩
  have code := numeral_code stages n
  unfold sourceCode at code ⊢
  simp only [eraseWith, code]
  rfl

/-- the signature is well-formed for every number. -/
theorem tight_formed (n : Nat) : WellFormed strict base (tight n) :=
  .fact stages_formed (check_typed n) (by simp [Tm.Scoped, numeral_scoped])
    (by simp [Erasable, numeral_erasable]) (check_runs n)

/-- every successful run of the fact has `n + 1` partial unfoldings. -/
theorem check_unfoldings {n budget steps unfoldings : Nat}
    (h : Succeeds strict base stages (check n) budget steps unfoldings) : unfoldings = n + 1 := by
  obtain ⟨e, code, run, _⟩ := h
  obtain ⟨e', code', run', _⟩ := check_runs n
  rw [code] at code'
  cases code'
  exact (Eval.deterministic run run').2.1

/-! ## the unrollings -/

/-- the unrolling of the constant at a depth. -/
abbrev walkAt (k j : Nat) : Tm := unroll (uniform k []) walkBlock j 0

/-- the target of the interpretation, -/
abbrev walkTarget (k : Nat) : Signature := (uniformTarget base k stages).sig

/-- the target has the two families. -/
theorem target_naturals (k : Nat) : Naturals (walkTarget k) := ⟨rfl, rfl⟩

/-- the unrolling at depth zero is the witness. -/
theorem walk_zero (k : Nat) : walkAt k 0 = walkWitness := rfl

/-- the unrolling at a successor depth is the body over the previous one, which is closed. -/
theorem walk_succ (k j : Nat) (closed : (walkAt k j).Scoped 0) :
    walkAt k (j + 1) = walkBody (walkAt k j) := by
  have same : (walkAt k j).shift = walkAt k j := closed_rename closed _
  change Tm.lam true natType (.split 1 0 .nil (.cons motive .nil) (.cons truth (.cons
    (.lam true natType (.lam true boolType (.app true (walkAt k j) (.var 1)))) .nil)) .nil
      (.var 0)) = _
  simp only [walkBody, caseOf, clause, same]

/-- a closed typed term is typed in every context. -/
theorem closed_typed {t A : Tm} (d : Judg S [] (.typed t A)) (Γ : Ctx) :
    Judg S Γ (.typed t A) := by
  have moved := d.rename (Δ := Γ) (r := fun n => n) (fun _ _ found => by cases found)
  simpa only [Form.rename, Tm.rename_id] using moved

/-- the body of the constant under its binder, over a closed test. -/
theorem body_typed (nat : Naturals S) {c : Tm} (dc : Judg S [] (.typed c testType)) :
    Judg S [natType] (.typed (caseOf c (.var 0)) boolType) :=
  nat.case_typed (closed_typed dc _) (.var .here)

/-- the body of the constant over a closed test, applied to a numeral, is the case on it. -/
theorem body_value (nat : Naturals S) {c : Tm} (dc : Judg S [] (.typed c testType)) (n : Nat) :
    Judg S [] (.equal (.app true (walkBody c) (numeral n)) (caseOf c (numeral n)) boolType) := by
  have out := Judg.beta (k := true) (B := boolType) (nat.type []) (nat.bool _)
    (body_typed nat dc) (nat.numeral [] n)
  have closed : c.shift = c := closed_rename dc.scoped _
  have one : (Tm.var 0).shift = .var 1 := rfl
  have inst : (caseOf c (.var 0)).inst (numeral n) = caseOf c (numeral n) := by
    simp [Tm.inst, Tm.subst, Sub.up, Sub.cons, closed, one, closed_subst dc.scoped]
  rwa [inst] at out

/-- every unrolling is a test. -/
theorem walk_typed (k j : Nat) : Judg (walkTarget k) [] (.typed (walkAt k j) testType) := by
  have nat := target_naturals k
  induction j with
  | zero =>
    rw [walk_zero]
    exact .lam (nat.type _) (nat.bool _) (boolRules nat.booleans _).2.2
  | succ j ih =>
    rw [walk_succ k j ih.scoped]
    exact .lam (nat.type _) (nat.bool _) (body_typed nat ih)

/-- **the unrolling at depth `j` is `True` at `n` exactly when `j` is at least `n + 1`**, and is
`False` otherwise. -/
theorem walk_value (k j : Nat) : ∀ n, Judg (walkTarget k) []
    (.equal (.app true (walkAt k j) (numeral n)) (if n < j then truth else falsity) boolType) := by
  have nat := target_naturals k
  induction j with
  | zero =>
    intro n
    rw [walk_zero, ite_eq_right (by omega)]
    exact .beta (B := boolType) (nat.type _) (nat.bool _) (boolRules nat.booleans _).2.2
      (nat.numeral _ n)
  | succ j ih =>
    intro n
    have prev := walk_typed k j
    rw [walk_succ k j prev.scoped]
    refine .trans (body_value nat prev n) ?_
    cases n with
    | zero =>
      rw [ite_eq_left (by omega)]
      exact nat.case_zero prev
    | succ n =>
      refine .trans (nat.case_succ prev n) ?_
      have out := ih n
      by_cases small : n < j
      · rw [ite_eq_left small] at out
        rw [ite_eq_left (by omega)]
        exact out
      · rw [ite_eq_right small] at out
        rw [ite_eq_right (by omega)]
        exact out

/-- a translation does not change a numeral. -/
theorem numeral_close (κ : Closing) (n : Nat) : (numeral n).close κ = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, Tm.close, ih]

/-- the translation of the test at one depth. -/
theorem check_close (k n : Nat) :
    (check n).close (uniform k stages) = .app true (walkAt k k) (numeral n) := by
  simp only [Tm.close, numeral_close]
  rfl

/-- **the bound on the depth is tight.** for every `u ≥ 1` there is a well-formed signature with one
run fact whose every successful run has `u` partial unfoldings, and the interpretation at depth
`u - 1` makes its boolean convertible to `False`. so reflexivity at `True` does not have the
translated type of the run proof there. the base has no table and no indexed family. -/
theorem depth_is_tight (u : Nat) (pos : 1 ≤ u) :
    ∃ (r : Stages) (b : Tm) (budget : Nat), WellFormed strict base (.fact b budget :: r) ∧
      (∀ {i earlier b budget}, ¬ HasFact r i earlier b budget) ∧
      (∃ steps, Succeeds strict base r b budget steps u) ∧
      (∀ {steps unfoldings}, Succeeds strict base r b budget steps unfoldings →
        unfoldings = u) ∧
      Judg (uniformTarget base (u - 1) r).sig []
        (.equal (b.close (uniform (u - 1) r)) falsity boolType) ∧
      ¬ Judg (uniformTarget base (u - 1) r).sig []
        (.typed reflTrue (.id boolType (b.close (uniform (u - 1) r)) truth)) := by
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
  have value : Judg (walkTarget n) []
      (.equal ((check n).close (uniform n stages)) falsity boolType) := by
    rw [check_close]
    have out := walk_value n n n
    rwa [ite_eq_right (Nat.lt_irrefl n)] at out
  refine ⟨stages, check n, 3 * n + 3, tight_formed n, ?_, ⟨_, check_runs n⟩, check_unfoldings,
    value, ?_⟩
  · intro _ _ _ _ f
    cases f with
    | there f => cases f
  · intro proof
    have nat := target_naturals n
    have un : Unrolled strictRun base (fun _ => n) stages :=
      WellFormed.unrolled (run := strictRun) stages_formed (NoFacts.justified (by
        intro _ _ _ _ f
        cases f with
        | there f => cases f))
    have wrong : Judg (walkTarget n) [] (.typed (.app true refute reflTrue) .void) :=
      .app (B := .void) (refute_typed nat.booleans) (.conv proof
        (.idCong (.reflexive (nat.bool _)) value (.reflexive (boolRules nat.booleans _).2.1)))
    obtain ⟨w, dw⟩ := un.defines.conservative formed.pure.ordered ⟨0, .void⟩ wrong
    exact (formed.pureTheorem _ .base).kernel.consistent dw

end LambdaP.Full.Stages.Tight
