/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealRecursors

/-!
# conversion at a method binder
-/

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime} {A B C D T x y : Tm} {v : Val} {k : Bool}

/-- compose chains of type conversions. -/
theorem TypePath.trans (h : TypePath S A B) (g : TypePath S B C) : TypePath S A C := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

/-- reverse a sequence of type conversions. -/
theorem TypePath.symm (h : TypePath S A B) : TypePath S B A := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact ih.trans (.step (.symm e) .refl)

/-- transfer typing along a sequence of conversions. -/
theorem TypePath.term (h : TypePath S A B) (t : Typed S x A) : Typed S x B := by
  induction h with
  | refl => exact t
  | step e _ ih => exact ih (.conv t e)

/-- transfer equality along a sequence of conversions. -/
theorem TypePath.equal (h : TypePath S A B) (t : Equal S x y A) : Equal S x y B := by
  induction h with
  | refl => exact t
  | step e _ ih => exact ih (.convEq t e)

/-- every link of a conversion chain preserves the chosen meaning. -/
theorem TypePath.same (h : TypePath S A B) (model : Interprets S S R) :
    meaningOf S R A = meaningOf S R B := by
  induction h with
  | refl => rfl
  | step e _ ih => exact (Interprets.equality model e).meanings.2.chosen.symm.trans ih

/-- transfer a runtime realiser along a sequence of conversions. -/
theorem TypePath.real (h : TypePath S A B) (model : Interprets S S R) (r : Real S R A x v) :
    Real S R B x v := by
  unfold Real at *
  rwa [← h.same model]

/-- read the conversion classes recorded at a product. -/
theorem Related.parts (t : Related S R (.pi k A B) x x) :
    (meaningOf S R (.pi k A B)).parts = some (TypePath S A,
      fun a D => El S (meaningOf S R A) A a a ∧ TypePath S (B.inst a) D) := by
  obtain ⟨_, _, m, _⟩ := t
  rw [m.chosen]
  cases m with
  | pi r dom =>
    cases r.fixed trivial
    rw [dom.chosen]
    rfl
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

/-- convertible products have convertible domains and convertible fibres
at each argument of the first domain. -/
theorem TypePath.products (h : TypePath S (.pi k A B) (.pi k C D)) (model : Interprets S S R)
    (fn : Typed S x (.pi k A B)) (a : Typed S y A) :
    TypePath S A C ∧ TypePath S (B.inst y) (D.inst y) := by
  have eq := congrArg Sem.parts (h.same model)
  rw [(Interprets.term model fn).parts, (Interprets.term model (h.term fn)).parts] at eq
  have pair := Option.some.inj eq
  have dom : TypePath S A = TypePath S C := congrArg Prod.fst pair
  have cod := congrArg (fun p : (Tm → Prop) × (Tm → Tm → Prop) => p.2 y (B.inst y)) pair
  have both : El S (meaningOf S R A) A y y ∧ TypePath S (B.inst y) (B.inst y) :=
    ⟨(Interprets.term model a).chosen, .refl⟩
  have d : TypePath S C A := (congrFun dom A).mp .refl
  exact ⟨d.symm, (Eq.mp cod both).2.symm⟩

/-- expose an abstraction in the declaration prefix. the final conversion
is read after closing the term in the ambient signature. -/
theorem Judg.lambdaView {Γ b σ} (d : Judg U Γ (.typed (.lam k A b) T))
    (ext : Extends U S) (sub : SubTyped S σ Γ []) :
    ∃ i j B, Judg U Γ (.typed A (.sort i)) ∧ Judg U (A :: Γ) (.typed B (.sort j)) ∧
      Judg U (A :: Γ) (.typed b B) ∧ TypePath S ((Tm.pi k A B).subst σ) (T.subst σ) := by
  generalize eq : Form.typed (.lam k A b) T = J at d
  induction d generalizing T σ <;> cases eq
  case lam ty cod _ _ body _ => exact ⟨_, _, _, ty, cod, body, .refl⟩
  case conv =>
    rename_i e _ _ ih
    obtain ⟨i, j, B, ty, cod, body, path⟩ := ih sub rfl
    exact ⟨i, j, B, ty, cod, body, path.trans (.step ((e.extend ext).subst sub) .refl)⟩

end LambdaP.Full
