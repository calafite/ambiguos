/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Names
import LambdaP.Run

/-!
# a signature with two partial blocks and two run facts

the base has the booleans. the first block is the constant `answer` of the introduction, with
witness `False` and body `True`. the first run fact proves that it equals `True`. a total definition
names this proof. the type of the second partial constant mentions the first one, and its boolean
test takes the named proof as an argument, so the second run fact uses the first.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.Example

open LambdaP.Full.PlainExamples

/-- the booleans, without definitions and tables. -/
def base : Base := ⟨⟨signature, fun _ => none⟩, fun _ _ => none⟩

/-- the constant `answer`. -/
abbrev answer : Tm := .const 0

/-- the statement that the constant is `True`. -/
abbrev isTrue : Tm := .id boolType answer truth

/-- the block of `answer`: the witness is `False` and the body is `True`. -/
def answerBlock : Stage := .partials [⟨0, boolType, falsity, truth⟩]

/-- the block of `next`, whose type mentions `answer`. -/
def nextBlock : Stage := .partials [⟨2, .pi true isTrue boolType,
  .lam true isTrue falsity, .lam true isTrue answer⟩]

/-- the test which uses the first run fact. -/
abbrev test : Tm := .app true (.const 2) (.const 1)

/-- the prefix up to the first run fact. -/
def first : Stages := [.fact answer 1, answerBlock]

/-- the prefix up to the block of `next`. -/
def second : Stages := nextBlock :: .total 1 isTrue (.byRun 1) :: first

/-- the whole signature. -/
def stages : Stages := .fact test 10 :: second

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := .family .empty rfl (bool_checked _)
  booleans := rfl
  tables := fun _ _ _ h => by cases h

/-- the total tables of a signature extend the base. -/
theorem bool_type {r : Stages} (h : (load base r).sig.families = signature.families) (Γ : Ctx) :
    Judge strict base r Γ (.typed boolType (.sort 0)) := by
  have base : Judg (load base r).sig Γ (.typed boolType (.sort 0)) :=
    (bool_checked _).form (by rw [h]; rfl) rfl .nil .nil
  exact base.source rfl

/-- a constructor of the booleans is typed in every prefix. -/
theorem bool_con {r : Stages} (h : (load base r).sig.families = signature.families) (Γ : Ctx)
    (c : Nat) (small : c < 2) :
    Judge strict base r Γ (.typed (.con 0 0 c .nil .nil) boolType) := by
  have found : (load base r).sig.families 0 = some boolFamily := by rw [h]; rfl
  match c, small with
  | 0, _ =>
    exact .con (F := boolFamily) (C := ⟨[], .nil⟩) found rfl rfl .nil .nil (bool_type h Γ)
  | 1, _ =>
    exact .con (F := boolFamily) (C := ⟨[], .nil⟩) found rfl rfl .nil .nil (bool_type h Γ)

/-- the first block is well-formed. -/
theorem answer_formed : WellFormed strict base [answerBlock] := by
  refine .partials (.base formed) (by simp) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, bool_type rfl _⟩, bool_con rfl _ 0 (by decide)⟩
  · exact bool_con (r := [answerBlock]) rfl _ 1 (by decide)
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-- the constant is a boolean wherever its block is in scope. -/
theorem answer_typed {r : Stages} {d : Partial} (h : opaques r 0 = some d) (ty : d.type = boolType)
    (Γ : Ctx) : Judge strict base r Γ (.typed answer boolType) := ty ▸ .partialConst h

/-- the run of the constant: one step and one partial unfolding. -/
theorem answer_runs : Succeeds strict base [answerBlock] answer 1 1 1 :=
  ⟨_, rfl, .glob (name := .part 0) (s := 0) (u := 0) rfl (.con .nil), by decide⟩

/-- the prefix with the first run fact is well-formed. -/
theorem first_formed : WellFormed strict base first :=
  .fact answer_formed (answer_typed rfl rfl _) trivial (by simp [Erasable]) answer_runs

/-- **T-ByRun**: the first run fact proves that the constant is `True`. -/
theorem answer_true {r : Stages} (h : HasFact r 1 [answerBlock] answer 1) (Γ : Ctx) :
    Judge strict base r Γ (.typed (.byRun 1) isTrue) := by
  obtain ⟨e, he, run, le⟩ := answer_runs
  exact .byRun h (answer_typed rfl rfl _) trivial he run le

/-- the statement is a type. -/
theorem isTrue_type {r : Stages} (h : (load base r).sig.families = signature.families)
    {d : Partial} (found : opaques r 0 = some d) (ty : d.type = boolType) (Γ : Ctx) :
    Judge strict base r Γ (.typed isTrue (.sort 0)) :=
  .id (bool_type h Γ) (answer_typed found ty Γ) (bool_con h Γ 1 (by decide))

/-- the prefix with the named proof and the second block is well-formed. -/
theorem second_formed : WellFormed strict base second := by
  have named : WellFormed strict base (.total 1 isTrue (.byRun 1) :: first) := by
    refine .total first_formed ⟨rfl, rfl⟩ ⟨⟨0, isTrue_type rfl rfl rfl _⟩, answer_true .here _⟩ ?_
    exact ⟨by simp [Erasable], rfl⟩
  refine .partials named (by simp) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, .pi (i := 0) (j := 0) (isTrue_type rfl rfl rfl _) (bool_type rfl _)⟩,
      .lam (isTrue_type rfl rfl rfl _) (bool_type rfl _) (bool_con rfl _ 0 (by decide))⟩
  · exact .lam (isTrue_type (r := second) rfl rfl rfl _) (bool_type rfl _)
      (answer_typed rfl rfl _)
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-- the second test is a boolean. -/
theorem test_typed : Judge strict base second [] (.typed test boolType) := by
  have fn : Judge strict base second [] (.typed (.const 2) (.pi true isTrue boolType)) :=
    .partialConst (d := ⟨2, .pi true isTrue boolType, .lam true isTrue falsity,
      .lam true isTrue answer⟩) rfl
  have proof : Judge strict base second [] (.typed (.const 1) isTrue) :=
    .const (body := .byRun 1) rfl (by simp [Tm.Scoped]) trivial (isTrue_type rfl rfl rfl _)
      (answer_true (.there (.there .here)) _)
  exact .app fn proof

/-- the run of the second test: four steps and two partial unfoldings. -/
theorem test_runs : Succeeds strict base second test 10 4 2 := by
  refine ⟨_, rfl, ?_, by decide⟩
  have computed : eval (machine base second) 20 .nil
      (.app (.glob (.part 2)) (.glob (totalName 1))) = some (trueValue, 4, 2) := rfl
  exact eval_sound _ _ _ _ _ _ _ computed

/-- **a well-formed signature with partial blocks and run facts**, one of which uses the other. -/
theorem stages_formed : WellFormed strict base stages :=
  .fact second_formed test_typed (by simp [Tm.Scoped]) (by simp [Erasable]) test_runs

/-- the second run fact proves that the test is `True`. -/
theorem test_true : Judge strict base stages [] (.typed (.byRun 4) (.id boolType test truth)) := by
  obtain ⟨e, he, run, le⟩ := test_runs
  exact .byRun .here test_typed (by simp [Tm.Scoped]) he run le

end LambdaP.Full.Stages.Example
