/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Reduction

/-!
# the rules are inhabited

the paper's thunked natural numbers as a family: the computed types of its
methods and the reduct of its eliminator are the expected terms, and the family,
its constructors and a thunked value are typable.
-/

namespace LambdaP.Full.Examples

/-- the one-constructor family. -/
def unitFamily : Family := ⟨[], 0, [⟨[], [⟨[], .nil⟩]⟩]⟩

/-- the unit type. -/
abbrev unitType : Tm := .data 0 0 .nil .nil

/-- its value. -/
abbrev unitValue : Tm := .con 0 0 0 .nil .nil

/-- `LZ` and `LS : (Unit → LazyNat) → LazyNat`. -/
def lazyFamily : Family :=
  ⟨[], 0, [⟨[], [⟨[], .nil⟩, ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩]⟩]⟩

/-- the thunked natural numbers. -/
abbrev lazyType : Tm := .data 1 0 .nil .nil

/-- the signature with the two families. -/
def signature : Signature :=
  ⟨fun n => if n = 0 then some unitFamily else if n = 1 then some lazyFamily else none,
    fun _ => none, fun _ => none⟩

/-- the method type of `LZ`. -/
theorem zero_method :
    methodType 1 lazyFamily 0 0 ⟨[], .nil⟩ = .app true (.var 0) (.con 1 0 0 .nil .nil) := rfl

/-- the method type of `LS`: its field, the hypothesis at every argument of the
field, and the motive at the constructed value. -/
theorem succ_method :
    methodType 1 lazyFamily 0 1 ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩ =
      .pi true (.pi true unitType lazyType)
        (.pi true (.pi true unitType (.app true (.var 2) (.app true (.var 1) (.var 0))))
          (.app true (.var 2) (.con 1 0 1 .nil (.cons (.var 1) .nil)))) := rfl

/-- the reduct of the eliminator at `LS g` passes `g` and the recursive thunk. -/
theorem succ_reduct (ms hs g method : Tm) :
    elimReduct 1 lazyFamily ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩ .nil ms hs
        (.cons g .nil) method =
      .app true (.app true method g)
        (.lam true unitType (.elim 1 0 .nil ms.shift hs.shift .nil
          (.app true g.shift (.var 0)))) := rfl

/-- nothing splits an empty list. -/
theorem no_split {α : Type} {before after : List α} {x : α} {P : Prop}
    (h : ([] : List α) = before ++ x :: after) : P := by
  cases before <;> cases h

/-- the unit type is a type. -/
theorem unit_typed (Γ : Ctx) : Judg signature Γ (.typed unitType (.sort 0)) := by
  have only : ∀ M' ∈ unitFamily.members, M' = ⟨[], [⟨[], .nil⟩]⟩ := by
    intro M' h; simpa [unitFamily] using h
  refine .data (F := unitFamily) (M := ⟨[], [⟨[], .nil⟩]⟩) (level := fun _ => 0) rfl rfl .nil .nil
    (fun _ _ _ h => no_split h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro M' m before t after h; rw [only M' m] at h; exact no_split h
  · intro M' m before t after h; rw [only M' m] at h; exact no_split h
  all_goals
    intro M' m C c
    rw [only M' m, List.mem_singleton] at c
    subst c
  · intro before k t after h; exact no_split h
  · intro before k t after h; exact no_split h
  · intro before k tele j idx after h; exact no_split h
  · intro before k tele j idx after h; exact no_split h
  · intro before k tele j idx after h; exact no_split h
  · rw [only M' m]; exact .nil

/-- a list with one member splits in one way. -/
theorem split_one {α : Type} {before after : List α} {x y : α}
    (h : [y] = before ++ x :: after) : before = [] ∧ x = y ∧ after = [] := by
  cases before with
  | nil => cases h; exact ⟨rfl, rfl, rfl⟩
  | cons a rest => cases rest <;> cases h

/-- **the thunked naturals are a type.** -/
theorem lazy_typed (Γ : Ctx) : Judg signature Γ (.typed lazyType (.sort 0)) := by
  have only : ∀ M' ∈ lazyFamily.members, M' = ⟨[], [⟨[], .nil⟩,
      ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩]⟩ := by
    intro M' h; simpa [lazyFamily] using h
  have ctors : ∀ C ∈ [(⟨[], .nil⟩ : Ctor),
      ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩],
      C = ⟨[], .nil⟩ ∨ C = ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩ := by
    intro C h; simpa using h
  have recursive : ∀ C ∈ [(⟨[], .nil⟩ : Ctor),
        ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩],
      ∀ before k tele j idx after, C.args = before ++ .recursive k tele j idx :: after →
        before = [] ∧ tele = [(true, unitType)] ∧ j = 0 ∧ idx = .nil := by
    intro C c before k tele j idx after h
    rcases ctors C c with rfl | rfl
    · exact no_split h
    · obtain ⟨empty, same, _⟩ := split_one h
      cases same
      exact ⟨empty, rfl, rfl, rfl⟩
  refine .data (F := lazyFamily) (M := ⟨[], [⟨[], .nil⟩,
      ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩]⟩) (level := fun _ => 0) rfl rfl
    .nil .nil (fun _ _ _ h => no_split h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro M' m before t after h; rw [only M' m] at h; exact no_split h
  · intro M' m before t after h; rw [only M' m] at h; exact no_split h
  · intro _ _ _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro M' m C c before k t after h
    rw [only M' m] at c
    rcases ctors C c with rfl | rfl
    · exact no_split h
    · obtain ⟨_, same, _⟩ := split_one h; cases same
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro M' m C c before k tele j idx after h earlier d later split
    rw [only M' m] at c
    obtain ⟨rfl, rfl, _, _⟩ := recursive C c _ _ _ _ _ _ h
    obtain ⟨rfl, rfl, _⟩ := split_one split
    exact unit_typed _
  · intro M' m C c before k tele j idx after h M'' found
    rw [only M' m] at c
    obtain ⟨rfl, rfl, rfl, rfl⟩ := recursive C c _ _ _ _ _ _ h
    cases found
    exact .nil
  · intro M' m C c
    rw [only M' m] at c ⊢
    rcases ctors C c with rfl | rfl <;> exact .nil

/-- `LZ` is a thunked natural. -/
theorem zero_typed (Γ : Ctx) : Judg signature Γ (.typed (.con 1 0 0 .nil .nil) lazyType) :=
  .con (F := lazyFamily) (C := ⟨[], .nil⟩) rfl rfl rfl .nil .nil (lazy_typed Γ)

/-- `LS` of a constant thunk is a thunked natural. -/
theorem succ_typed : Judg signature [] (.typed
    (.con 1 0 1 .nil (.cons (.lam true unitType (.con 1 0 0 .nil .nil)) .nil)) lazyType) := by
  have thunk : Judg signature [] (.typed (.lam true unitType (.con 1 0 0 .nil .nil))
      (.pi true unitType lazyType)) :=
    .lam (i := 0) (j := 0) (unit_typed _) (lazy_typed _) (zero_typed _)
  exact .con (F := lazyFamily) (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩)
    rfl rfl rfl .nil (.cons thunk .nil) (lazy_typed _)

end LambdaP.Full.Examples
