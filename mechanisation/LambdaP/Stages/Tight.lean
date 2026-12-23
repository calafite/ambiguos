/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Adequacy
import LambdaP.Full.Computation

/-!
# the bound on the depth is tight

a partial constant walks down a natural number and returns `True` at zero. its witness is the
constant `False`. the run at `n` unfolds the constant `n + 1` times and returns `True`. the
unrolling at depth `j` returns `True` at `n` when `j` is at least `n + 1` and `False` otherwise. so
the interpretation one level below the number of unfoldings gives the wrong boolean.

a partial body has no case analysis of its own in the kernel, because the source case is lowered to
the recursor or to a structural clause. here the case is a structural block `descend f` which
returns `True` at zero and calls `f` at the predecessor. its recursion hypothesis is not used, so
its runtime clause is a case without a recursive call.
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

/-- the case on a natural number. -/
abbrev branch (f t : Tm) : Tm :=
  .elim 1 0 .nil (.cons motive .nil) (.cons truth (.cons (clause f) .nil)) .nil t

/-- the structural block of the case, with the test as a fixed argument. -/
def descend : Block :=
  ⟨0, 1, [(true, testType)], .nil, .cons motive .nil, .cons truth (.cons (clause (.var 0)) .nil)⟩

/-- the kernel term of the block. -/
abbrev descendBody : Tm := .lam true testType (.lam true natType (branch (.var 1) (.var 0)))

/-- the type of the block. -/
abbrev descendType : Tm := .pi true testType testType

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

/-- the case is a boolean. -/
theorem branch (h : Naturals S) {f t : Tm} (df : Judg S Γ (.typed f testType))
    (dt : Judg S Γ (.typed t natType)) : Judg S Γ (.typed (branch f t) boolType) := by
  have step : Judg S Γ (.typed (Tight.clause f) (.pi true natType
      (.pi true (.app true motive (.var 0)) (.app true motive (Tight.succ (.var 1)))))) :=
    .conv (h.clause df) (.piCong (.reflexive (h.type _)) (.piCong
      (.symm (h.at_motive (.var .here)))
      (.symm (h.at_motive (h.succ (.var (.there .here)))))))
  exact .conv (.elim (F := naturals) (l := 0) (motive := motive) h.numbers rfl rfl .nil
    (.cons (.lam (h.type _) .sort (h.bool _)) .nil)
    (.cons (.conv (boolRules h.booleans _).2.1 (.symm (h.at_motive (h.zero _))))
      (.cons step .nil)) .nil dt) (h.at_motive dt)

/-- the kernel term of the block is typed. -/
theorem descend (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed descendBody descendType) :=
  .lam (h.test _) (h.test _) (.lam (h.type _) (h.bool _)
    (h.branch (.var (.there .here)) (.var .here)))

/-- the case at zero is `True`. -/
theorem branch_zero (h : Naturals S) {f : Tm} (df : Judg S Γ (.typed f testType)) :
    Judg S Γ (.equal (Tight.branch f Tight.zero) truth boolType) :=
  .iota (F := naturals) (C := ⟨[], .nil⟩) (method := truth) h.numbers rfl rfl rfl trivial trivial
    (h.branch df (h.zero _)) (boolRules h.booleans _).2.1

/-- the case at a successor calls the test at the predecessor. -/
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

/-- the block computes to the case. -/
theorem descend_unfold (h : Naturals S) (found : S.definitions 0 = some (descendType, descendBody))
    {f t : Tm} (df : Judg S [] (.typed f testType)) (dt : Judg S [] (.typed t natType)) :
    Judg S [] (.equal (.app true (.app true (.const 0) f) t) (Tight.branch f t) boolType) := by
  have closed : f.shift = f := closed_rename df.scoped _
  have open' : Judg S [testType] (.typed (.lam true natType (Tight.branch (.var 1) (.var 0)))
      testType) := .lam (h.type _) (h.bool _) (h.branch (.var (.there .here)) (.var .here))
  have unfold : Judg S [] (.equal (.const 0) descendBody descendType) :=
    .unfold found (by simp [Tm.Scoped]) (h.descend []).scoped
      (.pi (i := 0) (j := 0) (h.test _) (h.test _)) (h.descend [])
  have one : Judg S [] (.equal (.app true (.const 0) f)
      (.lam true natType (Tight.branch f.shift (.var 0))) testType) :=
    .trans (.appCong (B := testType) unfold (.reflexive df))
      (.beta (B := testType) (h.test _) (h.test _) open' df)
  refine .trans (.appCong (B := boolType) one (.reflexive dt)) ?_
  have out := Judg.beta (k := true) (B := boolType) (h.type []) (h.bool _)
    (h.branch (df.weaken natType) (.var .here)) dt
  have inst : (Tight.branch f.shift (.var 0)).inst t = Tight.branch f t := by
    rw [closed]
    simp [Tm.inst, Tm.subst, Sub.up, Sub.cons, closed_subst df.scoped, closed]
    rfl
  rw [inst] at out
  exact out

end Naturals

/-! ## the signature -/

/-- the base with the booleans and the natural numbers. -/
def base : Base := ⟨⟨signature.family 1 naturals, fun _ => none⟩, fun _ _ => none⟩

/-- the partial constant. -/
abbrev walk : Tm := .const 1

/-- its witness, the constant `False`. -/
abbrev walkWitness : Tm := .lam true natType falsity

/-- its body with a term in place of the constant. -/
abbrev walkBody (c : Tm) : Tm :=
  .lam true natType
    (.app true (.app true (.const 0) (.lam true natType (.app true c (.var 0)))) (.var 0))

/-- the partial block of one constant. -/
def walkBlock : List Partial := [⟨1, testType, walkWitness, walkBody walk⟩]

/-- the stage of the structural block. -/
def caseStage : Stages := [.block descend fun _ => descendType]

/-- the prefix of the run fact. -/
def stages : Stages := .partials walkBlock :: caseStage

/-- the boolean of the run fact. -/
abbrev check (n : Nat) : Tm := .app true walk (numeral n)

/-- **the signature with one run fact**: the test at `n`, with its cost as the budget. -/
def tight (n : Nat) : Stages := .fact (check n) (7 * n + 6) :: stages

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := .family (.family .empty rfl (bool_checked _)) rfl (Computation.checked _)
  booleans := rfl
  tables := fun _ _ _ h => by cases h

/-- the base has no table, so the theorem on the pure target is proved for it. -/
theorem covered : Covered base.program.sig :=
  .literal (NoPrimitives.literal fun _ => rfl)

/-- the two families in every prefix. -/
theorem naturals_in (r : Stages) : Naturals (load base r).sig :=
  ⟨by rw [(load_tables base r).1]; rfl, by rw [(load_tables base r).1]; rfl⟩

/-- the structural block is well-formed. -/
theorem case_formed : WellFormed strict base caseStage := by
  refine .block (F := naturals) (.base formed) rfl ?_
  intro j M h
  cases j with
  | succ j => cases j <;> cases h
  | zero =>
    cases h
    have nat := naturals_in []
    refine ⟨⟨rfl, rfl⟩, ⟨⟨0, ?_⟩, ?_⟩, ?_, rfl⟩
    · exact (Judg.pi (k := true) (i := 0) (j := 0) (nat.test []) (nat.test _)).source rfl
    · exact (nat.descend []).source rfl
    · change Erasable _ descendBody
      simp [Erasable, Tm.rename]

/-- the block is a definition after its stage. -/
theorem case_defined : (load base caseStage).sig.definitions 0 = some (descendType, descendBody) :=
  rfl

/-- the partial constant is well-formed. -/
theorem stages_formed : WellFormed strict base stages := by
  have nat := naturals_in caseStage
  have nat' := naturals_in stages
  refine .partials case_formed (by simp [walkBlock]) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [walkBlock, List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, (nat.test []).source rfl⟩, (Judg.lam (nat.type []) (nat.bool _)
      (boolRules nat.booleans _).2.2).source rfl⟩
  · have type : ∀ Γ, Judge strict base stages Γ (.typed natType (.sort 0)) :=
      fun Γ => (nat'.type Γ).source rfl
    have bool : ∀ Γ, Judge strict base stages Γ (.typed boolType (.sort 0)) :=
      fun Γ => (nat'.bool Γ).source rfl
    have call : ∀ Γ, Judge strict base stages Γ (.typed walk testType) :=
      fun _ => .partialConst (d := ⟨1, testType, walkWitness, walkBody walk⟩) rfl
    have head : ∀ Γ, Judge strict base stages Γ (.typed (.const 0) descendType) := by
      intro Γ
      have out : Judg (load base stages).sig Γ (.typed (.const 0) descendType) :=
        .const (body := descendBody) rfl (by simp [Tm.Scoped]) (nat'.descend []).scoped
          (.pi (i := 0) (j := 0) (nat'.test _) (nat'.test _)) (nat'.descend [])
      exact out.source rfl
    have inner : ∀ Γ, Judge strict base stages Γ
        (.typed (.lam true natType (.app true walk (.var 0))) testType) := fun Γ =>
      .lam (type _) (bool _) (Judge.app (call _) (.var .here))
    have two : ∀ Γ, Judge strict base stages Γ (.typed (.app true (.const 0)
        (.lam true natType (.app true walk (.var 0)))) testType) :=
      fun Γ => Judge.app (head _) (inner _)
    exact .lam (type _) (bool _) (Judge.app (two _) (.var .here))
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-- the test is a boolean. -/
theorem check_typed (n : Nat) : Judge strict base stages [] (.typed (check n) boolType) :=
  Judge.app (.partialConst (d := ⟨1, testType, walkWitness, walkBody walk⟩) rfl)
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

/-- the erasure of a numeral. -/
theorem numeral_code (n : Nat) : sourceCode base stages (numeral n) = some (natCode n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sourceCode at ih ⊢
    have found : (load base stages).sig.families 1 = some naturals := rfl
    simp only [numeral, eraseWith, found, naturals, Option.bind_eq_bind, Option.bind_some,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil, Arg.kept, ih]
    rfl

/-- numerals run to their values at no cost. -/
theorem numeral_runs (R : Runtime) (env : Val) (n : Nat) :
    Eval R env (natCode n) 0 0 (natValue n) := by
  induction n with
  | zero => exact .con .nil
  | succ n ih => exact .con (.pair ih .nil)

/-- the runtime clause of the structural block. -/
def descendCode : Expr :=
  .lam (.lam (.case (.var 0) (.alt (tag 1 0 0) (.con (tag 0 0 1) .nil)
    (.alt (tag 1 0 1) (.app (.var 2) (.var 0)) .noalt))))

/-- the runtime body of the partial constant. -/
def walkCode : Expr :=
  .lam (.app (.app (.glob (totalName 0)) (.lam (.app (.glob (.part 1)) (.var 0)))) (.var 0))

/-- the compiled block. -/
theorem descend_code : (machine base stages).globals (totalName 0) = some descendCode := rfl

/-- the compiled partial constant. -/
theorem walk_code : (machine base stages).globals (.part 1) = some walkCode := rfl

/-- **the run at `n`** unfolds the constant `n + 1` times in `7 n + 6` steps, wherever the argument
is a value of the environment or a numeral. -/
theorem walk_runs (n : Nat) : ∀ (env : Val) (arg : Expr),
    Eval (machine base stages) env arg 0 0 (natValue n) →
    Eval (machine base stages) env (.app (.glob (.part 1)) arg) (7 * n + 6) (n + 1) trueValue := by
  induction n with
  | zero =>
    intro env arg d
    exact .app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0) (s₃ := 4) (u₃ := 0)
      (.glob (name := .part 1) (s := 0) (u := 0) walk_code .lam) d
      (.app (s₁ := 2) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 0)
        (.app (s₁ := 1) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 0) (u₃ := 0)
          (.glob (name := totalName 0) (s := 0) (u := 0) descend_code .lam) .lam .lam)
        (.var rfl) (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl (.con .nil)))
  | succ n ih =>
    intro env arg d
    have inner := fun env' => ih (.pair (natValue n) env') (.var 0) (.var rfl)
    have out := Eval.app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0)
      (.glob (name := .part 1) (s := 0) (u := 0) walk_code .lam) d
      (.app (s₁ := 2) (u₁ := 0) (s₂ := 0) (u₂ := 0)
        (.app (s₁ := 1) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 0) (u₃ := 0)
          (.glob (name := totalName 0) (s := 0) (u := 0) descend_code .lam) .lam .lam)
        (.var rfl) (.caseCon (s₁ := 0) (u₁ := 0) (.var rfl) rfl
          (.app (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) (.var rfl) (inner _))))
    have steps : 1 + 0 + (2 + 0 + (0 + (0 + 0 + (7 * n + 6) + 1) + 1) + 1) + 1 =
        7 * (n + 1) + 6 := by omega
    have unfoldings : 1 + 0 + (0 + 0 + (0 + (0 + 0 + (n + 1)))) = n + 1 + 1 := by omega
    rw [steps, unfoldings] at out
    exact out

/-- the recorded run of the fact. -/
theorem check_runs (n : Nat) :
    Succeeds strict base stages (check n) (7 * n + 6) (7 * n + 6) (n + 1) := by
  refine ⟨.app (.glob (.part 1)) (natCode n), ?_, walk_runs n _ _ (numeral_runs _ _ n),
    Nat.le_refl _⟩
  have code := numeral_code n
  unfold sourceCode at code ⊢
  simp only [eraseWith, code]
  rfl

/-- the signature is well-formed for every number. -/
theorem tight_formed (n : Nat) : WellFormed strict base (tight n) :=
  .fact stages_formed (check_typed n) (by simp [Tm.Scoped, numeral_scoped])
    (by
      have num : ∀ m, Erasable (load base stages).sig (numeral m) := by
        intro m
        induction m with
        | zero => simp [numeral, Erasable]
        | succ m ih => simp [numeral, Erasable, ih]
      simp [Erasable, num]) (check_runs n)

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
abbrev walkAt (k j : Nat) : Tm := unroll (uniform k caseStage) walkBlock j 1

/-- the target of the interpretation, which has the structural block. -/
abbrev walkTarget (k : Nat) : Signature := (uniformTarget base k stages).sig

/-- the target has the two families. -/
theorem target_naturals (k : Nat) : Naturals (walkTarget k) := ⟨rfl, rfl⟩

/-- the target has the structural block. -/
theorem target_defined (k : Nat) :
    (walkTarget k).definitions 0 = some (descendType, descendBody) := rfl

/-- the unrolling at depth zero is the witness. -/
theorem walk_zero (k : Nat) : walkAt k 0 = walkWitness := rfl

/-- the unrolling at a successor depth is the body over the previous one. -/
theorem walk_succ (k j : Nat) : walkAt k (j + 1) = walkBody (walkAt k j) := rfl

/-- a closed typed term is typed in every context. -/
theorem closed_typed {t A : Tm} (d : Judg S [] (.typed t A)) (Γ : Ctx) :
    Judg S Γ (.typed t A) := by
  have moved := d.rename (Δ := Γ) (r := fun n => n) (fun _ _ found => by cases found)
  simpa only [Form.rename, Tm.rename_id] using moved

/-- a call of a closed test, as a test. -/
theorem call_typed (nat : Naturals S) {c : Tm} (dc : Judg S [] (.typed c testType)) (Γ : Ctx) :
    Judg S Γ (.typed (.lam true natType (.app true c (.var 0))) testType) :=
  .lam (nat.type _) (nat.bool _) (.app (B := boolType) (closed_typed dc _) (.var .here))

/-- the body of the constant under its binder, over a closed test. -/
theorem body_typed (nat : Naturals S)
    (found : S.definitions 0 = some (descendType, descendBody)) {c : Tm}
    (dc : Judg S [] (.typed c testType)) :
    Judg S [natType] (.typed (.app true (.app true (.const 0)
      (.lam true natType (.app true c (.var 0)))) (.var 0)) boolType) := by
  have head : Judg S [natType] (.typed (.const 0) descendType) :=
    .const found (by simp [Tm.Scoped]) (nat.descend []).scoped
      (.pi (i := 0) (j := 0) (nat.test _) (nat.test _)) (nat.descend [])
  exact .app (B := boolType) (.app (B := testType) head (call_typed nat dc _)) (.var .here)

/-- every unrolling is a test. -/
theorem walk_typed (k j : Nat) : Judg (walkTarget k) [] (.typed (walkAt k j) testType) := by
  have nat := target_naturals k
  induction j with
  | zero =>
    rw [walk_zero]
    exact .lam (nat.type _) (nat.bool _) (boolRules nat.booleans _).2.2
  | succ j ih =>
    rw [walk_succ]
    exact .lam (nat.type _) (nat.bool _) (body_typed nat (target_defined k) ih)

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
    have call := call_typed nat prev []
    have num := nat.numeral [] n
    rw [walk_succ]
    have one : Judg (walkTarget k) [] (.equal (.app true (walkBody (walkAt k j)) (numeral n))
        (.app true (.app true (.const 0) (.lam true natType (.app true (walkAt k j) (.var 0))))
          (numeral n)) boolType) := by
      have out := Judg.beta (k := true) (B := boolType) (nat.type []) (nat.bool _)
        (body_typed nat (target_defined k) prev) num
      simpa [Tm.inst, Tm.subst, Sub.up, Sub.cons, closed_subst prev.scoped] using out
    refine .trans one (.trans (nat.descend_unfold (target_defined k) call num) ?_)
    cases n with
    | zero =>
      rw [ite_eq_left (by omega)]
      exact nat.branch_zero call
    | succ n =>
      have step : Judg (walkTarget k) [] (.equal
          (.app true (.lam true natType (.app true (walkAt k j) (.var 0))) (numeral n))
          (.app true (walkAt k j) (numeral n)) boolType) := by
        have out := Judg.beta (k := true) (B := boolType) (nat.type []) (nat.bool _)
          (.app (B := boolType) (closed_typed prev _) (.var .here)) (nat.numeral [] n)
        simpa [Tm.inst, Tm.subst, Sub.cons, closed_subst prev.scoped] using out
      refine .trans (nat.branch_succ call n) (.trans step ?_)
      have out := ih n
      by_cases small : n < j
      · rw [ite_eq_left small] at out
        rw [ite_eq_left (by omega)]
        exact out
      · rw [ite_eq_right small] at out
        rw [ite_eq_right (by omega)]
        exact out

/-- the translation of the test at one depth. -/
theorem check_close (k n : Nat) :
    (check n).close (uniform k stages) = .app true (walkAt k k) (numeral n) := by
  have num : (numeral n).close (uniform k stages) = numeral n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [numeral, Tm.close, ih]
  simp only [Tm.close, num]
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
  refine ⟨stages, check n, 7 * n + 6, tight_formed n, ?_, ⟨_, check_runs n⟩, check_unfoldings,
    value, ?_⟩
  · intro _ _ _ _ f
    cases f with
    | there f => cases f with
      | there f => cases f
  · intro proof
    have nat := target_naturals n
    have un : Unrolled strictRun base (fun _ => n) stages :=
      WellFormed.unrolled (run := strictRun) stages_formed (NoFacts.justified (by
        intro _ _ _ _ f
        cases f with
        | there f => cases f with
          | there f => cases f))
    have wrong : Judg (walkTarget n) [] (.typed (.app true refute reflTrue) .void) :=
      .app (B := .void) (refute_typed nat.booleans) (.conv proof
        (.idCong (.reflexive (nat.bool _)) value (.reflexive (boolRules nat.booleans _).2.1)))
    obtain ⟨w, dw⟩ := un.defines.conservative formed.pure.ordered ⟨0, .void⟩ wrong
    exact (formed.pureTheorem covered _ .base).kernel.consistent dw

end LambdaP.Full.Stages.Tight
