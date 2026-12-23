/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Computation

/-!
# a total kernel table and a runtime restriction
-/

namespace LambdaP.Full.Tables

/-- a unary successor primitive on literals. -/
def next : Primitive :=
  ⟨[.litTy], .litTy, fun a => match a with
    | .cons (.lit n) .nil => some (.lit (n + 1))
    | _ => none⟩

/-- literals are first order at any depth. -/
theorem literal (S : Signature) (Γ : Ctx) : FirstOrder S Γ .litTy := by
  intro n
  cases n with
  | zero => trivial
  | succ => exact .inl (.reflexive .litTy)

/-- every canonical input receives a typed canonical answer. -/
theorem checked : next.Checked .empty where
  args := by
    intro before t after h
    obtain ⟨rfl, rfl, _⟩ := Examples.split_one h
    exact ⟨⟨0, .litTy⟩, literal _ _⟩
  result := ⟨⟨0, .litTy⟩, literal _ _⟩
  total := by
    intro a v tree args
    cases tree with
    | nil => cases args
    | cons h t =>
      cases args with
      | cons _ rest =>
        cases rest
        cases h with
        | lit => exact ⟨_, rfl⟩
        | con family => cases family
  entries := by
    refine ⟨fun v => match v with
      | .pair (.lit n) .nil => .lit (n + 1)
      | _ => .nil, ?_⟩
    intro a out entry
    simp only [next] at entry
    split at entry
    · cases entry
      refine ⟨⟨_, .cons .lit .nil⟩, .cons .lit .nil, .lit, ?_⟩
      intro v h
      cases h with
      | cons head tail => cases head; cases tail; exact .lit
    · cases entry

/-- the primitive and a transparent use of it. -/
def program : Program :=
  ⟨(Signature.empty.operation 0 next).define 0 .litTy (.prim 0 (.cons (.lit 3) .nil)),
    insertAt (fun _ => none) 0 (.prim 0 (.pair (.lit 3) .nil))⟩

/-- the definition checks in the earlier signature. -/
theorem pure_program : Pure program := by
  refine .define (.operation .empty rfl checked) rfl
    ⟨trivial, ⟨trivial, trivial⟩, ⟨0, .litTy⟩, ?_⟩ ⟨trivial, trivial⟩ rfl
  exact .prim (p := next) rfl (.cons .lit .nil) .litTy

/-- a table defined only at the input used by the program. -/
def restricted : Nat → Val → Option Val
  | 0, .pair (.lit 3) .nil => some (.lit 4)
  | _, _ => none

/-- a proper runtime restriction. -/
theorem runs : program.Runs (program.machine restricted) := by
  apply program.runs
  intro o p found v w entry
  unfold restricted at entry
  split at entry
  · cases found; cases entry
    exact ⟨.cons (.lit 3) .nil, .lit 4, .cons .lit .nil, rfl, .lit⟩
  · cases entry

/-- the kernel computes even at inputs omitted at runtime. -/
theorem kernel (n : Nat) : Judg program.sig []
    (.equal (.prim 0 (.cons (.lit n) .nil)) (.lit (n + 1)) .litTy) :=
  .primCompute (p := next) rfl rfl ⟨trivial, trivial⟩ trivial trivial
    (.cons .lit .nil) .litTy .lit

/-- a successful global lookup and primitive contraction. -/
theorem execution : Eval (program.machine restricted) .nil (.glob (totalName 0)) 2 0 (.lit 4) :=
  .glob (body := .prim 0 (.pair (.lit 3) .nil)) (s := 1) (u := 0) rfl
    (.prim (s := 0) (u := 0) (.pair .lit .nil) (.pair (.lit _) .nil) rfl)

/-- a retained occurrence under a dropped binder prevents erasure. -/
theorem rejected : ¬ Erasable program.sig
    (.lam false .litTy (.app true (.lam true .litTy (.lit 1)) (.var 0))) := by
  intro h
  cases h.2.2 rfl

/-- a dropped occurrence under the same binder needs no runtime argument. -/
theorem accepted : erase program.sig
    (.lam false .litTy (.app false (.lam false .litTy (.lit 1)) (.var 0))) =
      some (.lit 1) := rfl

end LambdaP.Full.Tables
