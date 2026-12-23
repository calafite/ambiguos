/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Substitution

/-!
# formed contexts and generation

the first lemmas toward presupposition: replacing the type of the newest
variable by an equal type, and reading the premises of a product back from any
typing of it.
-/

namespace LambdaP.Full

variable {Sg : Signature}

/-- a context in which every entry is a type over the entries before it. -/
inductive Formed (Sg : Signature) : Ctx → Prop where
  | nil : Formed Sg []
  | cons {Γ A i} : Formed Sg Γ → Judg Sg Γ (.typed A (.sort i)) → Formed Sg (A :: Γ)

/-- a type over a context. -/
def IsType (Sg : Signature) (Γ : Ctx) (A : Tm) : Prop := ∃ i, Judg Sg Γ (.typed A (.sort i))

/-- **context conversion**: the newest variable may take an equal type. -/
theorem Judg.convertHead {Γ A B J i} (equal : Judg Sg Γ (.equal A B (.sort i)))
    (d : Judg Sg (A :: Γ) J) : Judg Sg (B :: Γ) J := by
  have typed : SubTyped Sg Tm.var (A :: Γ) (B :: Γ) := by
    intro n C found
    rw [Tm.subst_var]
    cases found with
    | here =>
        refine .conv (.var .here) (Judg.rename (.symm equal) (r := Nat.succ) ?_)
        exact fun _ _ f => .there f
    | there deeper => exact .var (.there deeper)
  have moved := Judg.subst d typed
  have same : J.subst Tm.var = J := by
    cases J <;> simp only [Form.subst, Tm.subst_var]
  rwa [same] at moved

/-- **generation for products**: however a product was typed, its domain and
codomain are types. -/
theorem Judg.pi_parts {Γ k A B T} (d : Judg Sg Γ (.typed (.pi k A B) T)) :
    IsType Sg Γ A ∧ IsType Sg (A :: Γ) B := by
  generalize shape : Form.typed (.pi k A B) T = J at d
  induction d generalizing T <;> cases shape
  case pi => exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩⟩
  case conv => solve_by_elim

/-- the instance of a type under one binder is a type. -/
theorem IsType.inst {Γ A B a} (family : IsType Sg (A :: Γ) B) (argument : Judg Sg Γ (.typed a A)) :
    IsType Sg Γ (B.inst a) := by
  obtain ⟨i, typed⟩ := family
  refine ⟨i, ?_⟩
  have sub : SubTyped Sg (Sub.cons a Tm.var) (A :: Γ) Γ := by
    intro n C found
    cases found with
    | here =>
        rw [Tm.shift_subst_cons, Tm.subst_var]
        exact argument
    | there deeper =>
        rw [Tm.shift_subst_cons, Tm.subst_var]
        exact .var deeper
  exact Judg.subst typed sub

end LambdaP.Full
