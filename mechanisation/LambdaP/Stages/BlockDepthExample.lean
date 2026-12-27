/-
author: Walter Linhares
created: 2026-12-27
modified: 2026-12-27
-/

import LambdaP.Stages.Conservativity
import LambdaP.Stages.Example

set_option autoImplicit false
namespace LambdaP.Full.Stages.TwoBlocks
open LambdaP.Full.PlainExamples

/-- the first partial block. -/
def firstBlock : List Partial := [⟨0, boolType, falsity, truth⟩]
/-- a second block whose first member unfolds its second. -/
def secondBlock : List Partial := [⟨1, boolType, falsity, .const 2⟩, ⟨2, boolType, falsity, truth⟩]
/-- the first block and its recorded fact. -/
def first : Stages := [.fact (.const 0) 1, .partials firstBlock]
/-- the two blocks before the final recorded fact. -/
def second : Stages := .partials secondBlock :: first
/-- both facts, one for each block. -/
def stages : Stages := .fact (.const 1) 2 :: second
/-- the individual block levels. -/
def levels (firstDepth secondDepth : Nat) : Nat → Nat :=
  fun index => if index = 1 then firstDepth else if index = 3 then secondDepth else 0

/-- the first recorded fact is well formed. -/
theorem first_formed : WellFormed strict Example.base first := by
  exact Example.first_formed

/-- the second block is checked in the prefix of the first fact. -/
theorem second_formed : WellFormed strict Example.base second := by
  refine .partials first_formed (by simp [secondBlock]) ?_ ?_ ?_ ?_
  · intro d mem
    simp only [secondBlock, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro d mem
    simp only [secondBlock, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨⟨0, Example.bool_type rfl _⟩, Example.bool_con rfl _ 0 (by decide)⟩
  · intro d mem
    simp only [secondBlock, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .partialConst (d := ⟨2, boolType, falsity, truth⟩) rfl
    · exact Example.bool_con rfl _ 1 (by decide)
  · intro d mem
    simp only [secondBlock, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-- the second fact runs through both members of the second block. -/
theorem second_runs : Succeeds strict Example.base second (.const 1) 2 2 2 := by
  refine ⟨_, rfl, ?_, by decide⟩
  exact .glob (name := .part 1) rfl (.glob (name := .part 2) rfl (.con .nil))

/-- the example signature is well formed. -/
theorem stages_formed : WellFormed strict Example.base stages := by
  exact .fact second_formed (.partialConst (d := ⟨1, boolType, falsity, .const 2⟩) rfl)
    trivial (by simp [Erasable]) second_runs

/-- the first run charges its block once and no other block. -/
def firstCounts (index : Nat) : Nat := blockWeight (blockOf stages) (.part 0) index
/-- the second run charges its block twice and no other block. -/
def secondCounts (index : Nat) : Nat :=
  blockWeight (blockOf stages) (.part 2) index + blockWeight (blockOf stages) (.part 1) index

/-- the first fact has the stated block count. -/
theorem first_counted : BlockCounted (machine Example.base [.partials firstBlock]) (blockOf stages)
    .nil (.glob (.part 0)) 1 firstCounts trueValue := by
  change BlockCounted (machine Example.base [.partials firstBlock]) (blockOf stages)
    .nil (.glob (.part 0)) 1 (fun i => blockWeight (blockOf stages) (.part 0) i) trueValue
  simpa using
    (BlockCounted.glob (block := blockOf stages) (name := .part 0)
      (env := .nil) (s := 0) (c := fun _ => 0) (run := machine Example.base [.partials firstBlock])
      rfl (BlockCounted.con BlockCounted.nil))

/-- the second fact has the stated block count. -/
theorem second_counted : BlockCounted (machine Example.base second) (blockOf stages)
    .nil (.glob (.part 1)) 2 secondCounts trueValue := by
  change BlockCounted (machine Example.base second) (blockOf stages) .nil (.glob (.part 1)) 2
    (fun i => blockWeight (blockOf stages) (.part 2) i +
      blockWeight (blockOf stages) (.part 1) i) trueValue
  simpa using
    (BlockCounted.glob (block := blockOf stages) (name := .part 1)
      (env := .nil) (run := machine Example.base second) rfl
      (BlockCounted.glob (name := .part 2) rfl (BlockCounted.con BlockCounted.nil)))

/-- the two runs charge only their respective blocks. -/
theorem count_values : firstCounts 1 = 1 ∧ firstCounts 3 = 0 ∧
    secondCounts 1 = 0 ∧ secondCounts 3 = 2 := by decide

/-- the levels one and two cover the recorded runs. -/
theorem deep : DeepBlocks Example.base (blockOf stages) (levels 1 2) stages := by
  intro i earlier b budget fact
  cases fact with
  | here =>
    refine ⟨2, secondCounts, _, rfl, second_counted, by decide, ?_⟩
    intro block
    by_cases a : block = 1 <;> by_cases b : block = 3 <;>
      simp [secondCounts, blockWeight, blockOf, stages, second, first, firstBlock, secondBlock,
        member, levels, a, b, eq_comm] at *
  | there fact =>
    cases fact with
    | there fact =>
      cases fact with
      | here =>
        refine ⟨1, firstCounts, _, rfl, first_counted, by decide, ?_⟩
        intro block
        by_cases a : block = 1 <;> by_cases b : block = 3 <;>
          simp [firstCounts, blockWeight, blockOf, stages, second, first, firstBlock, secondBlock,
            member, levels, a, b, eq_comm] at *
      | there fact => cases fact with
        | there fact => cases fact

/-- the chosen depths preserve every judgement. -/
theorem interpretation {Γ : Ctx} {J : Form} (d : Judge strict Example.base stages Γ J) :
    Judg (target Example.base (fun n => levels 1 2 (n + 1)) stages).sig
      (closeCtx (unrolling (fun n => levels 1 2 (n + 1)) stages) Γ)
      (J.close (unrolling (fun n => levels 1 2 (n + 1)) stages)) :=
  (conservativity_of_block_depths stages_formed deep).2.1 d

/-- the signature is conservative over the base. -/
theorem sound : Conservative strict Example.base stages :=
  (conservativity_of_block_depths stages_formed deep).2.2.2.2.1

/-- reducing the first block below one makes its recorded fact false. -/
theorem first_sharp (secondDepth : Nat) :
    ¬ Justified Example.base (fun n => levels 0 secondDepth (n + 1)) stages := by
  intro just
  have wrong : Judg Example.base.program.sig [] (.equal falsity truth boolType) :=
    just (.there (.there .here))
  exact absurd ((Example.formed.pureTheorem _ .base).kernel.disjoint wrong) (by decide)

/-- reducing the second block below two makes its recorded fact false. -/
theorem second_sharp (firstDepth secondDepth : Nat) (small : secondDepth < 2) :
    ¬ Justified Example.base (fun n => levels firstDepth secondDepth (n + 1)) stages := by
  have cases : secondDepth = 0 ∨ secondDepth = 1 := by omega
  rcases cases with rfl | rfl <;> intro just
  · have wrong : Judg Example.base.program.sig [] (.equal falsity truth boolType) := just .here
    exact absurd ((Example.formed.pureTheorem _ .base).kernel.disjoint wrong) (by decide)
  · have wrong : Judg Example.base.program.sig [] (.equal falsity truth boolType) := just .here
    exact absurd ((Example.formed.pureTheorem _ .base).kernel.disjoint wrong) (by decide)

end LambdaP.Full.Stages.TwoBlocks