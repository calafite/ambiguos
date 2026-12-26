/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Interpretation

/-!
# infinite chains of inert declarations

a derivation over the union of a chain of environments is a derivation over one of them. so an
infinite chain of inert declarations is conservative as soon as every finite initial part has an
interpretation. the interpretations of the parts need not agree with each other.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- the first declarations of an infinite sequence, the latest first. -/
def initial (c : Nat → VConstVal) : Nat → List VConstVal
  | 0 => []
  | n + 1 => c n :: initial c n

/-- the environment `B n` is the base with the first `n` declarations of the sequence. -/
def Chain (E : VEnv) (c : Nat → VConstVal) (B : Nat → VEnv) : Prop :=
  ∀ n, Extends E (initial c n) (B n)

open Classical in
/-- the union of a sequence of environments. a constant has the declaration of some member. -/
noncomputable def union (B : Nat → VEnv) : VEnv where
  constants c := if h : ∃ ci n, (B n).constants c = some ci then some h.choose else none
  defeqs df := ∃ n, (B n).defeqs df

/-- the declarations determine the extension. -/
theorem Extends.unique {E B B' : VEnv} {Δ : List VConstVal} (h : Extends E Δ B)
    (h' : Extends E Δ B') : B = B' := by
  induction h generalizing B' with
  | nil => cases h'; rfl
  | cons _ _ add ih =>
    cases h' with
    | cons ext _ add' =>
      cases ih ext
      exact Option.some.inj (add.symm.trans add')

/-- the members of a chain grow. -/
theorem Chain.mono {E : VEnv} {c : Nat → VConstVal} {B : Nat → VEnv} (chain : Chain E c B)
    {m n : Nat} (le : m ≤ n) : B m ≤ B n := by
  induction le with
  | refl => exact .rfl
  | @step n _ ih =>
    refine ih.trans ?_
    have next : Extends E (c n :: initial c n) (B (n + 1)) := chain (n + 1)
    cases next with
    | cons ext _ add => exact (chain n).unique ext ▸ addConst_le add

/-- a constant of the union is a constant of some member. -/
theorem union_constants {B : Nat → VEnv} {c : Name} {ci : VConstant}
    (h : (union B).constants c = some ci) : ∃ n, (B n).constants c = some ci := by
  simp only [union] at h
  split at h
  · next found => cases h; exact found.choose_spec
  · cases h

/-- each member of a chain is a part of the union. -/
theorem Chain.le_union {E : VEnv} {c : Nat → VConstVal} {B : Nat → VEnv} (chain : Chain E c B)
    (n : Nat) : B n ≤ union B where
  constants := by
    intro name ci here
    have found : ∃ ci n, (B n).constants name = some ci := ⟨ci, n, here⟩
    obtain ⟨m, there⟩ := found.choose_spec
    have a := (chain.mono (Nat.le_max_left m n)).constants there
    have b := (chain.mono (Nat.le_max_right m n)).constants here
    simp only [union, dite_eq_left found]
    exact a.symm.trans b
  defeqs h := ⟨n, h⟩

/-- **a derivation mentions finitely many declarations**: a derivation over the union of a chain is
a derivation over one of its members. -/
theorem Chain.finite {E : VEnv} {c : Nat → VConstVal} {B : Nat → VEnv} (chain : Chain E c B)
    {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr} (H : (union B).IsDefEq U Γ e1 e2 A) :
    ∃ n, (B n).IsDefEq U Γ e1 e2 A := by
  have left : ∀ {m n : Nat} {Γ : List VExpr} {e1 e2 A : VExpr},
      (B m).IsDefEq U Γ e1 e2 A → (B (max m n)).IsDefEq U Γ e1 e2 A :=
    fun h => h.mono (chain.mono (Nat.le_max_left ..))
  have right : ∀ {m n : Nat} {Γ : List VExpr} {e1 e2 A : VExpr},
      (B n).IsDefEq U Γ e1 e2 A → (B (max m n)).IsDefEq U Γ e1 e2 A :=
    fun h => h.mono (chain.mono (Nat.le_max_right ..))
  induction H with
  | bvar h => exact ⟨0, .bvar h⟩
  | symm _ ih => exact ih.imp fun _ => .symm
  | trans _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .trans (left h1) (right h2)⟩
  | sortDF h1 h2 h3 => exact ⟨0, .sortDF h1 h2 h3⟩
  | constDF h1 h2 h3 h4 h5 =>
    obtain ⟨n, h⟩ := union_constants h1
    exact ⟨n, .constDF h h2 h3 h4 h5⟩
  | appDF _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .appDF (left h1) (right h2)⟩
  | lamDF _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .lamDF (left h1) (right h2)⟩
  | forallEDF _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .forallEDF (left h1) (right h2)⟩
  | defeqDF _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .defeqDF (left h1) (right h2)⟩
  | beta _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .beta (left h1) (right h2)⟩
  | eta _ ih => exact ih.imp fun _ => .eta
  | proofIrrel _ _ _ ih1 ih2 ih3 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    obtain ⟨_, h3⟩ := ih3
    exact ⟨_, .proofIrrel (left h1) (right (left h2)) (right (right h3))⟩
  | extra h1 h2 h3 =>
    obtain ⟨n, h⟩ := h1
    exact ⟨n, .extra h h2 h3⟩

/-- **the remark on infinite chains**: if every finite initial part has an interpretation, the
union of the chain is conservative over the base. -/
theorem Chain.conservative {E : VEnv} {c : Nat → VConstVal} {B : Nat → VEnv} (chain : Chain E c B)
    (base : E.Ordered) (parts : ∀ n, ∃ s, Interpretation E (initial c n) s) (U : Nat) :
    Conservative E (union B) U := by
  rintro P type ⟨p, proof⟩
  obtain ⟨n, proof⟩ := chain.finite proof
  obtain ⟨s, h⟩ := parts n
  exact h.conservative (chain n) base U P type ⟨p, proof⟩

end LeanTheory
