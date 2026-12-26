/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TablePure
import LambdaP.Full.IndexedExamples
import LambdaP.Run

/-!
# a table over data next to an indexed family

the signature has the booleans, a table on them, and then the length indexed lists. the table reads
data, so the theorem for tables on literals does not apply. the lists have an index, so the
theorem for unindexed families does not apply, and they are not plain. every table precedes the
indexed family, so the theorem for the early order applies. the program calls the table on
`true`, the runtime table has only that entry, and the run of the erased call is a realiser of the
kernel term.
-/

namespace LambdaP.Full.TableExamples

open LambdaP.Full.PlainExamples LambdaP.Full.IndexedExamples

/-- the call of the table on `true`. -/
abbrev body : Tm := .prim 0 (.cons (.con 0 0 1 .nil .nil) .nil)

/-- the erased call: the table applied to the tuple which holds the tag of `true`. -/
def code : Expr := .prim 0 (.pair (.con (tag 0 0 1) .nil) .nil)

/-- the erasure of the call. -/
theorem erased : erase tableThenVec body = some code := rfl

/-- the call is a literal. -/
theorem body_typed : Judg tableThenVec [] (.typed body .litTy) :=
  .prim (p := toLit) rfl
    (.cons ((con_typed 1 (by decide)).extend
      ((Extends.operation toLit rfl).trans (.family vecFamily rfl))) .nil) .litTy

/-- the definition is checked. -/
theorem definition : DefinitionChecked tableThenVec .litTy body :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, ⟨0, .litTy⟩, body_typed⟩

/-- the definition is erasable. -/
theorem erasable : Erasable tableThenVec body := by
  simp [Erasable]

/-- the program of the example. -/
def program : Program :=
  ⟨tableThenVec.define 0 .litTy body, insertAt (fun _ => none) 0 code⟩

/-- the program is admitted by the declaration rules. -/
theorem pure_program : Pure program :=
  .define (P := ⟨tableThenVec, fun _ => none⟩)
    (.family (.operation (.family .empty rfl (bool_checked _)) rfl toLit_checked) rfl
      (vec_checked _)) rfl definition erasable erased

/-- the declarations of the program are in the early order. -/
theorem early : Early program.sig true := .define tableThenVec_early rfl definition

/-- the table reads data. -/
theorem not_literal : ¬ LiteralTables program.sig := by
  intro h
  have := h (o := 0) (p := toLit) (by
    simp [program, tableThenVec, Signature.define, Signature.family, extended, Signature.operation,
      insertAt]) boolType (by simp [toLit])
  simp [boolType] at this

/-- the lists have an index. -/
theorem not_unindexed : ¬ Unindexed program.sig := by
  intro h
  have := h (f := 1) (F := vecFamily) (by
    simp [program, tableThenVec, Signature.define, Signature.family, insertAt])
    (vecFamily.members.head (by simp [vecFamily])) (List.head_mem _)
  simp [vecFamily] at this

/-- the lists are not plain, so the theorem for plain programs does not apply. -/
theorem not_plain : ¬ ∀ f F, program.sig.families f = some F → F.Plain := by
  intro h
  have := (h 1 vecFamily (by
    simp [program, tableThenVec, Signature.define, Signature.family, insertAt])).1
  simp [vecFamily] at this

/-- the runtime table: the only entry is `true`. -/
def restricted : Nat → Val → Option Val
  | 0, .pair (.con t .nil) .nil => if t = tag 0 0 1 then some (.lit 1) else none
  | _, _ => none

/-- the runtime of the program. -/
def machine : Runtime := program.machine restricted

/-- the runtime runs the program. -/
theorem runs : program.Runs machine := by
  apply program.runs
  intro o p found v w entry
  unfold restricted at entry
  split at entry
  · split at entry
    · rename_i eq
      cases entry
      have pe : p = toLit := by
        simp [program, tableThenVec, Signature.define, Signature.family, extended,
          Signature.operation, insertAt] at found
        exact found.symm
      subst pe
      subst eq
      exact ⟨.cons (.con 0 0 1 .nil .nil) .nil, .lit 1,
        .cons (.con rfl rfl rfl (by simp) trivial trivial .nil) .nil, rfl, .lit⟩
    · cases entry
  · cases entry

/-- the erased call runs to the literal returned by the table. -/
theorem execution : ∃ steps unfoldings, Eval machine .nil code steps unfoldings (.lit 1) :=
  ⟨_, _, .prim (.pair (.con .nil) .nil) (.pair (.con .nil) .nil) rfl⟩

/-- **realisation for a table over data in a signature with an indexed family.** the run of the
erased call is a realiser of the kernel term, so the kernel term reduces to the literal which the
run returns. -/
theorem call : Reduces program.sig body (.lit 1) .litTy := by
  have ext : Extends tableThenVec program.sig := Extends.define .litTy body rfl
  have ty : Typed program.sig body .litTy := body_typed.extend ext
  have er : erase program.sig body = some code := erased
  obtain ⟨_, _, ev⟩ := execution
  have real := pure_program.early_realisation early machine runs ty erasable er ev
  obtain ⟨n, eq, red⟩ := Real.literal real
  cases eq
  exact red

/-- the pure theorem for the example: kernel claims and adequacy at every observation type. -/
theorem sound : PureTheorem program machine :=
  pure_program.pure_early early machine

end LambdaP.Full.TableExamples
