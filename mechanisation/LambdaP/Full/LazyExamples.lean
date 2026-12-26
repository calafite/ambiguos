/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.LiteralPure
import LambdaP.Full.Examples
import LambdaP.Run

/-!
# lazy naturals, folded by a recursor

the thunked naturals have a recursive field with a binder: `LS` takes a function from the unit
type to the naturals. the recursion hypothesis of the successor method is a function from the unit
type, and its runtime value is a closure. the fold below sends zero to 7 and a successor to the
fold of the value of its thunk at the unit. the realisation theorem for every family turns the run
of the erased recursor, which calls the recursor from inside the closure of the hypothesis, into a
conversion of the kernel term.
-/

namespace LambdaP.Full.LazyExamples

open LambdaP.Full.Examples

/-- the unit type. -/
abbrev U : Tm := unitType

/-- the thunked naturals. -/
abbrev N : Tm := lazyType

/-- the zero of the thunked naturals. -/
abbrev zeroN : Tm := .con 1 0 0 .nil .nil

/-- the successor of a thunk. -/
abbrev succN (g : Tm) : Tm := .con 1 0 1 .nil (.cons g .nil)

/-- the thunk which returns zero. -/
abbrev thunk : Tm := .lam true U zeroN

/-- the number one. -/
abbrev one : Tm := succN thunk

/-- the motive is constant. -/
abbrev motive : Tm := .lam true N .litTy

/-- the method for zero. -/
abbrev zeroMethod : Tm := .lit 7

/-- the method for a successor applies the recursion hypothesis to the unit. -/
abbrev succMethod : Tm :=
  .lam true (.pi true U N) (.lam true (.pi true U (.app true motive (.app true (.var 1) (.var 0))))
    (.app true (.var 0) unitValue))

/-- the fold of a thunked natural. -/
abbrev fold (t : Tm) : Tm :=
  .elim 1 0 .nil (.cons motive .nil) (.cons zeroMethod (.cons succMethod .nil)) .nil t

/-- the closed definition: the fold of one. -/
abbrev body : Tm := fold one

/-- the motive is a function into the first universe. -/
theorem motive_typed (Γ : Ctx) : Judg signature Γ (.typed motive (.pi true N (.sort 0))) :=
  .lam (lazy_typed _) .sort .litTy

/-- the motive computes at every thunked natural. -/
theorem at_motive {Γ t} (h : Judg signature Γ (.typed t N)) :
    Judg signature Γ (.equal (.app true motive t) .litTy (.sort 0)) :=
  .beta (B := .sort 0) (lazy_typed _) .sort .litTy h

/-- the value of the unit type is typed. -/
theorem unit_value (Γ : Ctx) : Judg signature Γ (.typed unitValue U) :=
  .con (F := unitFamily) (C := ⟨[], .nil⟩) rfl rfl rfl .nil .nil (unit_typed Γ)

/-- the type of the thunk of a successor is a type. -/
theorem thunk_type (Γ : Ctx) : Judg signature Γ (.typed (.pi true U N) (.sort 0)) :=
  .pi (unit_typed _) (lazy_typed _)

/-- the type of the recursion hypothesis is a type, in the context of the thunk. -/
theorem hyp_type (Γ : Ctx) : Judg signature (.pi true U N :: Γ)
    (.typed (.pi true U (.app true motive (.app true (.var 1) (.var 0)))) (.sort 0)) :=
  .pi (unit_typed _) (.app (A := N) (B := .sort 0) (motive_typed _)
    (.app (A := U) (B := N) (.var (.there .here)) (.var .here)))

/-- the method for zero has the type of the motive at zero. -/
theorem zero_method (Γ : Ctx) : Judg signature Γ (.typed zeroMethod (.app true motive zeroN)) :=
  .conv .lit (.symm (at_motive (zero_typed Γ)))

/-- the method for a successor before conversion of its result. -/
theorem succ_raw (Γ : Ctx) : Judg signature Γ (.typed succMethod
    (.pi true (.pi true U N) (.pi true (.pi true U (.app true motive (.app true (.var 1) (.var 0))))
      .litTy))) :=
  .lam (thunk_type _) (.pi (hyp_type _) .litTy)
    (.lam (hyp_type _) .litTy
      (.conv (.app (A := U) (B := .app true motive (.app true (.var 2) (.var 0)))
        (.var .here) (unit_value _))
        (at_motive (.app (A := U) (B := N) (.var (.there .here)) (unit_value _)))))

/-- the method for a successor has the type required by the eliminator. -/
theorem succ_method (Γ : Ctx) : Judg signature Γ (.typed succMethod
    (.pi true (.pi true U N) (.pi true (.pi true U (.app true motive (.app true (.var 1) (.var 0))))
      (.app true motive (succN (.var 1)))))) :=
  .conv (succ_raw Γ) (.piCong (.reflexive (thunk_type _)) (.piCong (.reflexive (hyp_type _))
    (.symm (at_motive (.con (F := lazyFamily) (C := ⟨[.recursive true [(true, unitType)] 0 .nil],
      .nil⟩) rfl rfl rfl .nil (.cons (.var (.there .here)) .nil) (lazy_typed _))))))

/-- the elimination at the dependent result type. -/
theorem elimination {Γ t} (h : Judg signature Γ (.typed t N)) :
    Judg signature Γ (.typed (fold t) (.app true motive t)) :=
  .elim (F := lazyFamily) (l := 0) (motive := motive) rfl rfl rfl .nil
    (.cons (motive_typed _) .nil) (.cons (zero_method Γ) (.cons (succ_method Γ) .nil)) .nil h

/-- the fold is a literal. -/
theorem result {Γ t} (h : Judg signature Γ (.typed t N)) : Judg signature Γ (.typed (fold t) .litTy) :=
  .conv (elimination h) (at_motive h)

/-- the erased code: the recursor applied to the erased methods and the retained tuple of the
number, whose only field is the closure of the thunk. -/
def code : Expr :=
  .app (.app (.app (.glob (recName 1 0)) (.lit 7)) (.lam (.lam (.app (.var 0) (.con 0 .nil)))))
    (.con 5 (.pair (.lam (.con 1 .nil)) .nil))

/-- the erasure of the definition. -/
theorem erased : erase signature body = some code := rfl

/-- the definition is checked. -/
theorem definition : DefinitionChecked signature .litTy body :=
  ⟨trivial, by simp [Tm.Scoped], ⟨0, .litTy⟩, result succ_typed⟩

/-- the definition is erasable. -/
theorem erasable : Erasable signature body := by
  simp [Erasable, eraseWith, Layout.push]

/-- the program of the example. -/
def program : Program :=
  ⟨signature.define 0 .litTy body, insertAt (fun _ => none) 0 code⟩

/-- the program is admitted by the declaration rules. -/
theorem pure_program : Pure program :=
  .define (P := ⟨signature, fun _ => none⟩)
    (.family (.family .empty rfl (unit_checked _)) rfl (lazy_checked rfl)) rfl definition erasable
    erased

/-- the thunked naturals are not flat: the recursive field has a binder. -/
theorem not_flat : ¬ lazyFamily.Flat := by
  intro h
  have := h ⟨[], [⟨[], .nil⟩, ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩]⟩
    (by simp [lazyFamily]) ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩
    (by simp) (.recursive true [(true, unitType)] 0 .nil) (by simp)
  simp [Arg.Flat] at this

/-- there is no table. -/
theorem no_tables : NoPrimitives program.sig := fun _ => rfl

/-- the runtime of the program. -/
def machine : Runtime := program.machine (fun _ _ => none)

/-- the runtime runs the program. -/
theorem runs : program.Runs machine := program.runs _ (fun _ _ h => by cases h)

/-- the erased code runs to the literal. the hypothesis of the successor is a closure which calls
the recursor on the value of the thunk. -/
theorem execution : ∃ steps unfoldings, Eval machine .nil code steps unfoldings (.lit 7) := by
  obtain ⟨s, u, ran⟩ : ∃ s u, LambdaP.eval machine 60 .nil code = some (.lit 7, s, u) :=
    ⟨_, _, rfl⟩
  exact ⟨s, u, LambdaP.eval_sound _ _ _ _ _ _ _ ran⟩

/-- **realisation for the thunked naturals.** the run of the erased recursor is a realiser of the
kernel term, so the kernel term reduces to the literal which the run returns. -/
theorem fold_one : Reduces program.sig body (.lit 7) .litTy := by
  have ext : Extends signature program.sig := Extends.define .litTy body rfl
  have ty : Typed program.sig body .litTy := (result succ_typed).extend ext
  obtain ⟨_, _, ev⟩ := execution
  have real := pure_program.literal_realisation no_tables.literal machine runs ty erasable
    erased ev
  obtain ⟨n, eq, red⟩ := Real.literal real
  cases eq
  exact red

/-- the pure theorem for the thunked naturals: kernel claims and adequacy at every observation
type, with no restriction on the recursive field. -/
theorem sound : PureTheorem program machine :=
  pure_program.pure no_tables.literal machine

end LambdaP.Full.LazyExamples
