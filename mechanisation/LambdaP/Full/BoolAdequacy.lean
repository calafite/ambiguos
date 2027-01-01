/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PlainExamples
import LambdaP.Full.PlainReadback
import LambdaP.Full.Shapes

/-!
# adequacy of erasure at the booleans

the booleans are an observation type with a decoding. given the realisation of erasure, a closed
erasable boolean whose erasure runs to a value is convertible to the decoding of the value.
-/

namespace LambdaP.Full.PlainExamples

/-- decodes the value of a boolean: the tag of the constructor `true`, else `false`. -/
def boolQuote : Val → Tm
  | .con t _ => if t = tag 0 0 1 then .con 0 0 1 .nil .nil else .con 0 0 0 .nil .nil
  | _ => .con 0 0 0 .nil .nil

/-- the retained tree of a boolean constructor is its tag. -/
theorem bool_retained (c : Nat) (ctor : c < 2) :
    retainedTree signature (.con 0 0 c .nil .nil) = some (.con (tag 0 0 c) .nil) := by
  have member : boolFamily.members[0]? = some ⟨[], [⟨[], .nil⟩, ⟨[], .nil⟩]⟩ := rfl
  have ctorE : (⟨[], [⟨[], .nil⟩, ⟨[], .nil⟩]⟩ : Member).ctors[c]? = some ⟨[], .nil⟩ := by
    match c, ctor with
    | 0, _ => rfl
    | 1, _ => rfl
  have he : eraseWith signature totalName Layout.openVars
      (.fields (([] : List Arg).map Arg.kept)) .nil = some .nil := by
    simp [eraseWith]
  have node := erase_con (S := signature) (f := 0) (j := 0) (c := c) (p := .nil) (us := .nil)
    (F := boolFamily) (M := ⟨[], [⟨[], .nil⟩, ⟨[], .nil⟩]⟩) (C := ⟨[], .nil⟩) rfl member ctorE he
  unfold retainedTree
  rw [node]
  rfl

/-- **a decoding at the booleans.** a typed constructor tree of the booleans is `false` or `true`,
and the decoding of its tag is that constructor. -/
theorem bool_decoding : Decoding signature boolType boolQuote := by
  intro C v tree ty rt
  cases tree with
  | lit =>
    rcases bool_canonical ty with h | h <;> cases h.of_value trivial
  | con _ _ _ _ =>
    rcases bool_canonical ty with h | h
    · have e := h.of_value trivial
      cases e
      rw [bool_retained 0 (by decide)] at rt
      cases rt
      have : boolQuote (.con (tag 0 0 0) .nil) = .con 0 0 0 .nil .nil := by
        simp [boolQuote, tag, code]
      rw [this]
      exact .reflexive ty
    · have e := h.of_value trivial
      cases e
      rw [bool_retained 1 (by decide)] at rt
      cases rt
      have : boolQuote (.con (tag 0 0 1) .nil) = .con 0 0 1 .nil .nil := by
        simp [boolQuote]
      rw [this]
      exact .reflexive ty

/-- the booleans are an observation type. -/
theorem bool_observation : Observation signature boolType :=
  ⟨⟨0, bool_typed []⟩, bool_first_order_with false []⟩

/-- the program of the booleans: the family, no definitions. -/
def program : Program := ⟨signature, fun _ => none⟩

/-- the runtime environment of the program of the booleans, with no atomic tables. -/
def machine : Runtime := program.machine fun _ _ => none

/-- the runtime environment runs the program. -/
theorem machine_runs : program.Runs machine :=
  program.runs _ fun o p h => by
    simp [program, signature, Signature.family, Signature.empty] at h

/-- **adequacy of erasure at the booleans**, given the realisation of erasure: a closed erasable
boolean whose erasure runs to a value is convertible to the decoding of the value. -/
theorem bool_adequate (real : Realisation program machine) {u v e steps unfoldings}
    (ty : Typed signature u boolType) (erasable : Erasable signature u)
    (he : erase signature u = some e) (ev : Eval machine .nil e steps unfoldings v) :
    Equal signature u (boolQuote v) boolType :=
  ordered.plain_adequate (P := program) plain_signature machine real machine_runs
    bool_observation ty erasable he ev _ bool_decoding

end LambdaP.Full.PlainExamples
