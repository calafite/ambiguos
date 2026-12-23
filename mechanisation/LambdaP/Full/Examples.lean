/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Declarations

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
  (Signature.empty.family 0 unitFamily).family 1 lazyFamily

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

/-- a list with one member splits in one way. -/
theorem split_one {α : Type} {before after : List α} {x y : α}
    (h : [y] = before ++ x :: after) : before = [] ∧ x = y ∧ after = [] := by
  cases before with
  | nil => cases h; exact ⟨rfl, rfl, rfl⟩
  | cons a rest => cases rest <;> cases h

/-- unit needs no earlier declarations. -/
theorem unit_checked (S : Signature) : unitFamily.Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, unitFamily]
  · intro Δ t d
    cases d with
    | index m h => simp [unitFamily] at m; subst m; exact no_split h
    | ordinary m c h | domain m c h _ =>
        simp [unitFamily] at m; subst m; simp at c; subst c; exact no_split h
  · intro Δ N ix d
    cases d with
    | child m c h _ =>
        simp [unitFamily] at m; subst m; simp at c; subst c; exact no_split h
    | result m c =>
        simp [unitFamily] at m; subst m; simp at c; subst c; exact .nil

/-- the unit type is a type. -/
theorem unit_typed (Γ : Ctx) : Judg signature Γ (.typed unitType (.sort 0)) :=
  (unit_checked _).form rfl rfl .nil .nil

/-- the thunked naturals need only unit. -/
theorem lazy_checked {S : Signature} (unit : S.families 0 = some unitFamily) :
    lazyFamily.Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, lazyFamily]; intros; assumption
  · intro Δ t d
    cases d with
    | index m h => simp [lazyFamily] at m; subst m; exact no_split h
    | ordinary m c h =>
        simp [lazyFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact no_split h
        · obtain ⟨_, eq, _⟩ := split_one h; cases eq
    | domain m c h split =>
        simp [lazyFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact no_split h
        · obtain ⟨rfl, eq, _⟩ := split_one h
          cases eq
          obtain ⟨rfl, rfl, _⟩ := split_one split
          exact (unit_checked _).form unit rfl .nil .nil
  · intro Δ N ix d
    cases d with
    | child m c h found =>
        simp [lazyFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact no_split h
        · obtain ⟨rfl, eq, _⟩ := split_one h
          cases eq
          cases found
          exact .nil
    | result m c =>
        simp [lazyFamily] at m; subst m; simp at c
        rcases c with rfl | rfl <;> exact .nil

/-- a finite ordered signature with functional recursion. -/
theorem ordered : Ordered signature :=
  .family (.family .empty rfl (unit_checked _)) rfl (lazy_checked rfl)

/-- the thunked naturals are a type. -/
theorem lazy_typed (Γ : Ctx) : Judg signature Γ (.typed lazyType (.sort 0)) :=
  (lazy_checked rfl).form rfl rfl .nil .nil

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
