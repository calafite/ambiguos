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

/-! ## two spellings of the parameters of an inhabited type -/

/-- a member of a family is interpreted by the relation of its family at its own parameters. -/
theorem Meaning.dataInv (h : Meaning S R i (.data f j p ix) T) :
    ∃ F Φ, S.families f = some F ∧ T = dataSem S R Φ f F p j ix := by
  cases h with
  | sort r => cases r.1.of_value trivial
  | void r => cases r.1.of_value trivial
  | litTy r => cases r.1.of_value trivial
  | id r _ _ _ => cases r.1.of_value trivial
  | pi r _ _ _ _ => cases r.1.of_value trivial
  | data r found _ _ _ _ _ _ _ =>
    cases r.fixed trivial
    exact ⟨_, _, found, rfl⟩

variable {y y' q iy : Tm} {f' j' : Nat}

/-- **the law of parameters.** if two members of families are related as types and the first has
an inhabitant, then both are the same member of the same family, and the parameters of both are
typed equal to the parameters of the constructor which the inhabitant reduces to. so two
spellings of the parameters of an inhabited type are convertible, as parameter spines. -/
theorem Related.dataParams (h : Related S R (.sort i) (.data f j p ix) (.data f' j' q iy))
    (inhabited : Related S R (.data f j p ix) y y') :
    f = f' ∧ j = j' ∧ ∃ F M C c p₁ a₁, S.families f = some F ∧ F.members[j]? = some M ∧
      M.ctors[c]? = some C ∧ Judg S [] (.fieldsEqual p p₁ (bound F.params) blank) ∧
      Judg S [] (.fieldsEqual q p₁ (bound F.params) blank) ∧
      Reduces S y (.con f j c p₁ a₁) (.data f j p ix) := by
  obtain ⟨T, m, n⟩ := h.decode
  obtain ⟨F, Φ, found, eT⟩ := m.dataInv
  obtain ⟨F', Ψ, found', eT'⟩ := n.dataInv
  have rel := (inhabited.atMeaning m).2.2.2
  subst eT
  have same : (dataSem S R Φ f F p j ix).rel = (dataSem S R Ψ f' F' q j' iy).rel :=
    congrArg Sem.rel eT'
  have rel' : DataRel S Ψ f' F' q (.value j' iy y y') := by
    have e : DataRel S Φ f F p (.value j ix y y') = DataRel S Ψ f' F' q (.value j' iy y y') :=
      congrFun (congrFun same y) y'
    exact Eq.mp e rel
  cases rel with
  | value member ctor ep₁ ep₂ r₁ r₂ _ _ _ =>
    cases rel' with
    | value member' ctor' ep₁' ep₂' r₁' r₂' _ _ _ =>
      have e := r₁.unique r₁' trivial trivial
      cases e
      rw [found] at found'
      cases found'
      refine ⟨rfl, rfl, F, _, _, _, _, _, found, member, ctor, ep₁, ep₁', r₁⟩

end LambdaP.Full
