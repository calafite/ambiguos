/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Interpret

/-!
# semantic instantiation of telescopes
-/

namespace LambdaP.Full

/-- all judgements of a prefix are interpreted in an ambient model. -/
def Interprets (U S : Signature) (R : Runtime) : Prop :=
  ∀ {Γ J}, Judg U Γ J → Interpreted S R Γ J

/-- formation and interpretation of every entry over the ones before it. -/
def Telescope (S : Signature) (R : Runtime) (Γ : Ctx) (ts : List Tm) : Prop :=
  ∀ before A after, ts = before ++ A :: after →
    ∃ i, Judg S (before.reverse ++ Γ) (.typed A (.sort i)) ∧
      Linked S R (before.reverse ++ Γ) (.sort i) A A

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {A x y z : Tm} {ts : List Tm}
  {σ τ : Sub} {p : Primitive}

/-- a head type can be read in the current context. -/
theorem Telescope.head (h : Telescope S R Γ (A :: ts)) :
    ∃ i, Judg S Γ (.typed A (.sort i)) ∧ Linked S R Γ (.sort i) A A :=
  h [] A ts rfl

/-- each tail starts in the context extended by the head. -/
theorem Telescope.tail (h : Telescope S R Γ (A :: ts)) : Telescope S R (A :: Γ) ts := by
  intro before t after e
  have r := h (A :: before) t after (by rw [e]; rfl)
  rw [List.reverse_cons, List.append_assoc] at r
  exact r

/-- a related spine supplies related substitutions for the full context. -/
theorem SpineAt.env (h : SpineAt S R (bound ts) σ x y z) (types : Telescope S R Γ ts)
    (base : Env S R Γ σ τ) :
    Env S R (ts.reverse ++ Γ) (x.spineSub σ) (z.spineSub τ) := by
  induction ts generalizing Γ σ τ x y z with
  | nil => cases h; exact base
  | cons A ts ih =>
      cases h with
      | cons _ head tail =>
          obtain ⟨i, ty, m⟩ := types.head
          rw [List.reverse_cons, List.append_assoc]
          have out := ih tail types.tail (base.push ⟨i, ty⟩ (m base.left base) head)
          exact out

/-- a related spine can be based at its own first endpoint. -/
theorem SpineAt.base {es} (h : SpineAt S R es σ x y z) : SpineAt S R es σ x x z := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons a.left b ih

/-- interchange the two endpoints without changing the base. -/
theorem SpineAt.swap {es} (h : SpineAt S R es σ x y z) : SpineAt S R es σ x z y := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons b a ih

/-- reading a model telescope as a pair of closing substitutions. -/
theorem Tele.env {l r} (h : Tele S (meaningOf S R) ts σ τ x y l r)
    (types : Telescope S R Γ ts) (base : Env S R Γ σ τ) :
    Env S R (ts.reverse ++ Γ) l r := by
  induction h generalizing Γ with
  | nil => exact base
  | cons head _ ih =>
      obtain ⟨i, ty, m⟩ := types.head
      obtain ⟨left, right⟩ := (m base.left base).meanings
      rw [List.reverse_cons, List.append_assoc]
      exact ih types.tail (.cons base ⟨i, ty⟩ left right head)

/-- ordinary arguments of an interpreted primitive form a telescope. -/
theorem Primitive.Checked.telescope (h : p.Checked U) (ext : Extends U S)
    (ih : Interprets U S R) : Telescope S R [] p.args := by
  intro before t after e
  rw [List.append_nil]
  obtain ⟨i, d⟩ := (h.args before t after e).1
  exact ⟨i, d.extend ext, ih d⟩

/-- equal inputs have related result types, including dependent results. -/
theorem Primitive.Checked.results (h : p.Checked U) (ext : Extends U S)
    (ih : Interprets U S R) (args : SpineAt S R (bound p.args) blank x y z) :
    ∃ i, Related S R (.sort i) (p.result.instSpine x) (p.result.instSpine z) := by
  obtain ⟨i, ty⟩ := h.result.1
  have sub := args.env (h.telescope ext ih) (Env.nil (τ := blank))
  rw [List.append_nil] at sub
  have m : Linked S R p.args.reverse (.sort i) p.result p.result := ih ty
  exact ⟨i, m sub.left sub⟩

end LambdaP.Full
