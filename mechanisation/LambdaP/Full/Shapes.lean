/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PlainFamilies

/-!
# head forms of semantic types

the semantic type of a product records that it comes from a product, and the semantic type of a
family member records that it comes from a family. two types which one semantic type interprets
therefore have the same head form. this separates a product from a member of a family even when
both are empty, which a comparison of their relations alone cannot do. the consequence for first
order types is that a retained recursive field with binders never has a first order type in an
interpreted environment.
-/

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime} {i : Nat} {k : Bool} {T : Sem} {B C p ix : Tm} {f j : Nat}

/-- a value only reduces to itself. -/
theorem Steps.of_value {t u : Tm} (h : Steps S t u) (v : t.IsValue) : u = t := by
  cases h with
  | refl => rfl
  | step s _ => exact absurd v (Red.value S s rfl)

/-- a product is interpreted by a semantic type with the head form of products. -/
theorem Meaning.pi_shape (h : Meaning S R i (.pi k B C) T) : T.shape = .pi := by
  cases h with
  | sort r => cases r.1.of_value trivial
  | void r => cases r.1.of_value trivial
  | litTy r => cases r.1.of_value trivial
  | id r _ _ _ => cases r.1.of_value trivial
  | pi r _ _ _ _ => rfl
  | data r _ _ _ _ _ _ _ _ => cases r.1.of_value trivial

/-- a member of a family is interpreted by a semantic type with the head form of families. -/
theorem Meaning.data_shape (h : Meaning S R i (.data f j p ix) T) : T.shape = .data := by
  cases h with
  | sort r => cases r.1.of_value trivial
  | void r => cases r.1.of_value trivial
  | litTy r => cases r.1.of_value trivial
  | id r _ _ _ => cases r.1.of_value trivial
  | pi r _ _ _ _ => cases r.1.of_value trivial
  | data r _ _ _ _ _ _ _ _ => rfl

/-- the literal type is interpreted by a semantic type with the head form of literals. -/
theorem Meaning.lit_shape (h : Meaning S R i .litTy T) : T.shape = .lit := by
  cases h with
  | sort r => cases r.1.of_value trivial
  | void r => cases r.1.of_value trivial
  | litTy r => rfl
  | id r _ _ _ => cases r.1.of_value trivial
  | pi r _ _ _ _ => cases r.1.of_value trivial
  | data r _ _ _ _ _ _ _ _ => cases r.1.of_value trivial

/-- **a product is never related to a member of a family.** -/
theorem Related.pi_not_data (h : Related S R (.sort i) (.pi k B C) (.data f j p ix)) : False := by
  obtain ⟨T, m, n⟩ := h.decode
  have e := m.pi_shape
  rw [n.data_shape] at e
  cases e

/-- **a product is never related to the literal type.** -/
theorem Related.pi_not_lit (h : Related S R (.sort i) (.pi k B C) .litTy) : False := by
  obtain ⟨T, m, n⟩ := h.decode
  have e := m.pi_shape
  rw [n.lit_shape] at e
  cases e

/-- **a member of a family is never related to the literal type.** -/
theorem Related.data_not_lit (h : Related S R (.sort i) (.data f j p ix) .litTy) : False := by
  obtain ⟨T, m, n⟩ := h.decode
  have e := m.data_shape
  rw [n.lit_shape] at e
  cases e

variable {Γ : Ctx} {σ : Sub}

/-- in an interpreted environment no product converts to a member of a family. -/
theorem Interprets.pi_not_data (ih : Interprets U S R) {l : Nat}
    (d : Judg U Γ (.equal (.pi k B C) (.data f j p ix) (.sort l))) (env : Env S R Γ σ σ) :
    False :=
  (ih d env env).pi_not_data

/-- in an interpreted environment no product converts to the literal type. -/
theorem Interprets.pi_not_lit (ih : Interprets U S R) {l : Nat}
    (d : Judg U Γ (.equal (.pi k B C) .litTy (.sort l))) (env : Env S R Γ σ σ) : False :=
  (ih d env env).pi_not_lit

/-- a recursive field with at least one binder cannot be first order at an interpreted
environment: its type is a product, and no product converts to a literal or to a member. -/
theorem FirstStep.no_binders (ih : Interprets U S R) {P : Ctx → Tm → Prop} {allFields : Bool}
    {b : Tm} {rest : List (Bool × Tm)} {D : Tm}
    (h : FirstStep U allFields P Γ (pis ((k, b) :: rest) D)) (env : Env S R Γ σ σ) : False := by
  rcases h with eq | ⟨f, F, j, M, p, ix, _, _, eq, _⟩
  · exact ih.pi_not_lit eq env
  · exact ih.pi_not_data eq env

end LambdaP.Full
