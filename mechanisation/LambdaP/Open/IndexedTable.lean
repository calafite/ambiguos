/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.PureTheorem
import LambdaP.Full.IndexedExamples

/-!
# a table whose argument is typed by an indexed family

the argument of the table is a list of length zero, so the table cannot be declared before the
lists. the table has one entry, the empty list. it is total because the other constructor has the
index one, and the prefix does not prove zero equal to one.
-/

set_option autoImplicit false

namespace LambdaP.Full.IndexedTable

open LambdaP.Full.IndexedExamples

variable {S : Signature} {Γ : Ctx} {f : Nat} {n : Tm}

/-- the lists of literals of a given length. -/
abbrev listOf (f : Nat) (n : Tm) : Tm := .data f 0 (.cons .litTy .nil) (.cons n .nil)

/-- the empty list. -/
abbrev emptyList (f : Nat) : Tm := .con f 0 0 (.cons .litTy .nil) .nil

/-- the table on the lists of length zero, with one entry. -/
def onEmpty (f : Nat) : Primitive :=
  ⟨[listOf f (.lit 0)], .litTy, fun
    | .cons (.con g 0 0 .nil) .nil => if g = f then some (.lit 7) else none
    | _ => none⟩

/-- the lists of a given length are a type. -/
theorem list_form (found : S.families f = some vecFamily) (d : Judg S Γ (.typed n .litTy)) :
    Judg S Γ (.typed (listOf f n) (.sort 0)) :=
  (vec_checked S).form found rfl (.cons .litTy .nil) (.cons d .nil)

/-- the empty list has length zero. -/
theorem empty_typed (found : S.families f = some vecFamily) :
    Judg S Γ (.typed (emptyList f) (listOf f (.lit 0))) :=
  .con (F := vecFamily) (C := ⟨[], .cons (.lit 0) .nil⟩) found rfl rfl (.cons .litTy .nil) .nil
    (list_form found .lit)

/-- the lists of literals are first order: every field is a literal or a list of literals. -/
theorem list_first_order (found : S.families f = some vecFamily)
    (d : Judg S Γ (.typed n .litTy)) : FirstOrder S Γ (listOf f n) := by
  refine ⟨fun Γ A => A = .litTy ∨ ∃ n, A = listOf f n ∧ Judg S Γ (.typed n .litTy), ?_,
    .inr ⟨n, rfl, d⟩⟩
  rintro Γ A (rfl | ⟨n, rfl, d⟩)
  · exact .inl (.reflexive .litTy)
  · refine .inr ⟨f, vecFamily, 0, _, _, _, found, rfl, .reflexive (list_form found d), ?_⟩
    intro C hC before a after e
    simp at hC
    rcases hC with rfl | rfl
    · exact Examples.no_split e
    · rcases before with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> simp at e
      · obtain ⟨rfl, -⟩ := e
        exact ⟨fun _ => rfl, fun _ => .inl rfl⟩
      · obtain ⟨rfl, rfl, -⟩ := e
        exact ⟨fun _ => rfl, fun _ => .inl rfl⟩
      · obtain ⟨rfl, rfl, rfl, -⟩ := e
        refine ⟨fun _ => rfl, fun _ => .inr ⟨.var 1, rfl, ?_⟩⟩
        exact .var (.there .here)

/-- **a closed value of the lists of length zero is the empty list**, in every ordered signature. -/
theorem empty_only (sig : Ordered S) (found : S.families f = some vecFamily) {x : Tm}
    (value : x.IsValue) (d : Judg S [] (.typed x (listOf f (.lit 0)))) :
    ∃ p, x = .con f 0 0 p .nil := by
  have world : ModelWorld S ⟨fun _ => none, fun _ _ => none, fun _ => .unit⟩ := ⟨sig, sig.model _⟩
  have rel := world.rel found (M := ⟨[.litTy], _⟩) rfl (.cons .litTy .nil) (.cons .lit .nil)
    (Interprets.term world.model d)
  cases rel with
  | @value _ _ _ _ c C M q a _ _ mem ctor _ _ red _ fields sp _ =>
    cases mem
    cases red.fixed value
    rcases c with _ | _ | c
    · cases ctor
      cases fields
      exact ⟨_, rfl⟩
    · cases ctor
      obtain ⟨_, _, index⟩ := sp
      cases index with
      | cons e _ =>
        have same := e.2.2.2
        rw [show Tm.litTy.subst ((Tm.cons .litTy .nil).spineSub blank) = .litTy from rfl,
          (lit_meaning S _).chosen] at same
        obtain ⟨m, one, zero⟩ := same
        cases one.fixed trivial
        cases zero.fixed trivial
    · cases ctor

/-- **the table is checked** in every ordered signature with the lists. -/
theorem onEmpty_checked (sig : Ordered S) (found : S.families f = some vecFamily) :
    (onEmpty f).Checked S where
  args := by
    intro before t after h
    obtain ⟨rfl, rfl, _⟩ := Examples.split_one h
    exact ⟨⟨0, list_form found .lit⟩, list_first_order found .lit⟩
  result := ⟨⟨0, .litTy⟩, FirstOrderWith.literal _ _ _⟩
  total := by
    intro a v tree args
    cases tree with
    | nil => cases args
    | cons hx ht =>
      cases args with
      | cons dx rest =>
        cases ht with
        | cons => cases rest
        | nil =>
          obtain ⟨p, rfl⟩ := empty_only sig found (by cases hx <;> trivial) dx
          exact ⟨.lit 7, by simp [Primitive.lookup, onEmpty, Tm.skeleton]⟩
  entries := by
    intro key out entry
    simp only [onEmpty] at entry
    split at entry
    · split at entry
      · rename_i eq
        cases entry
        subst eq
        exact ⟨.cons (emptyList _) .nil, _, _, rfl,
          .cons (.con found rfl rfl (by simp) ⟨trivial, trivial⟩ trivial .nil) .nil,
          .cons (empty_typed found) .nil, .lit, .lit⟩
      · cases entry
    · cases entry

/-- the lists and then the table on them. -/
def listThenTable : Signature := vecSig.operation 0 (onEmpty 0)

/-- the signature is in declaration order. -/
theorem listThenTable_ordered : Ordered listThenTable :=
  .operation vec_ordered rfl (onEmpty_checked vec_ordered rfl)

/-- **the kernel claims hold for a table which reads an indexed family.** -/
theorem listThenTable_kernel : PureKernel listThenTable := listThenTable_ordered.kernel

end LambdaP.Full.IndexedTable
