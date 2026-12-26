/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Trees

/-!
# interpretation of open judgements

read the type at a common substitution and the two terms at substitutions
related to it. a spine extends the common substitution with its own entries.
-/

namespace LambdaP.Full

/-- two terms agree at every related pair over a common base. -/
def Linked (S : Signature) (R : Runtime) (Γ : Ctx) (A t u : Tm) : Prop :=
  ∀ {ρ σ τ}, Env S R Γ ρ σ → Env S R Γ ρ τ →
    Related S R (A.subst ρ) (t.subst σ) (u.subst τ)

/-- each head is compared at the type given by the preceding base entries. -/
inductive SpineAt (S : Signature) (R : Runtime) :
    List Entry → Sub → Tm → Tm → Tm → Prop where
  | nil {b} : SpineAt S R [] b .nil .nil .nil
  | cons {e es b x a a' z s s'} :
      Related S R (e.type.subst b) x a →
      Related S R (e.type.subst b) x a' →
      SpineAt S R es (if e.binds then Sub.cons x b else b) z s s' →
      SpineAt S R (e :: es) b (.cons x z) (.cons a s) (.cons a' s')

/-- interpretation of a spine judgement. -/
def LinkedFields (S : Signature) (R : Runtime) (Γ : Ctx) (es : List Entry)
    (b : Sub) (s t : Tm) : Prop :=
  ∀ {ρ σ τ}, Env S R Γ ρ σ → Env S R Γ ρ τ →
    SpineAt S R es (fun i => (b i).subst ρ) (s.subst ρ) (s.subst σ) (t.subst τ)

/-- the four forms of the induction assertion. -/
def Interpreted (S : Signature) (R : Runtime) (Γ : Ctx) : Form → Prop
  | .typed t A => Linked S R Γ A t t
  | .equal t u A => Linked S R Γ A t u
  | .fields s es b => LinkedFields S R Γ es b s s
  | .fieldsEqual s t es b => LinkedFields S R Γ es b s t

variable {S : Signature} {R : Runtime} {Γ : Ctx} {A B t u v : Tm} {i : Nat}
  {ρ σ τ : Sub} {b : Sub} {es : List Entry}

/-- the first term respects both substitutions. -/
theorem Linked.left (h : Linked S R Γ A t u) : Linked S R Γ A t t :=
  fun l r => (h l r).trans (h r r).symm

/-- the second term respects both substitutions. -/
theorem Linked.right (h : Linked S R Γ A t u) : Linked S R Γ A u u :=
  fun l r => (h l l).symm.trans (h l r)

/-- semantic symmetry. -/
theorem Linked.symm (h : Linked S R Γ A t u) : Linked S R Γ A u t :=
  fun l r => (h r l).symm

/-- semantic transitivity. -/
theorem Linked.trans (h : Linked S R Γ A t u) (k : Linked S R Γ A u v) :
    Linked S R Γ A t v := fun l r => (h l r).trans (k r r)

/-- conversion of the common type. -/
theorem Linked.convert (h : Linked S R Γ A t u) (k : Linked S R Γ (.sort i) A B) :
    Linked S R Γ B t u := fun l r => (h l r).convert (k l.left l.left)

/-- the empty tuple respects all substitutions. -/
theorem LinkedFields.nil : LinkedFields S R Γ [] b .nil .nil := fun _ _ => .nil

/-- add an entry, extending the base only for a binding entry. -/
theorem LinkedFields.cons {e : Entry} {x y : Tm}
    (head : Linked S R Γ (e.type.subst b) x y)
    (tail : LinkedFields S R Γ es (if e.binds then Sub.cons x b else b) t u) :
    LinkedFields S R Γ (e :: es) b (.cons x t) (.cons y u) := by
  intro ρ σ τ l r
  have a := head.left l.left l
  have a' := head l.left r
  rw [Tm.subst_subst] at a a'
  have z := tail l r
  rw [base_subst] at z
  exact .cons a a' z

/-- the base spine is typed and the first spine is equal to it. -/
theorem SpineAt.first (h : SpineAt S R es b t u v) :
    Judg S [] (.fields t es b) ∧ Judg S [] (.fieldsEqual t u es b) := by
  induction h with
  | nil => exact ⟨.nil, .nilEq⟩
  | cons a _ _ ih => exact ⟨.cons a.checked.left ih.1, .consEq a.checked.equal ih.2⟩

/-- the second spine is equal to the base spine. -/
theorem SpineAt.second (h : SpineAt S R es b t u v) :
    Judg S [] (.fieldsEqual t v es b) := by
  induction h with
  | nil => exact .nilEq
  | cons _ a _ ih => exact .consEq a.checked.equal ih

/-- an ordinary telescope starting at its first spine gives a model telescope. -/
theorem SpineAt.tele {ts} (h : SpineAt S R (bound ts) b t t v) (b' : Sub) :
    Tele S (meaningOf S R) ts b b' t v (t.spineSub b) (v.spineSub b') := by
  induction ts generalizing b b' t v with
  | nil => cases h; exact .nil
  | cons a ts ih =>
    cases h with
    | cons _ d rest => exact .cons d.chosen (ih rest _)

/-- expansion at the first endpoint with equality supplied separately. -/
theorem Related.prepend (sig : Ordered S) (h : Related S R A u v)
    (eq : Equal S t u A) (steps : Steps S t u) : Related S R A t v :=
  h.expand (CheckedPair.ofEq sig eq).left ⟨steps, h.checked.left, eq⟩

/-- one typed equality suffices to justify the expansions on both sides. -/
theorem Related.contracts {t' u'} (h : Related S R A t' u') (pair : CheckedPair S A t u)
    (eq : Equal S t t' A) (l : Steps S t t') (r : Steps S u u') : Related S R A t u :=
  h.expandBoth pair ⟨l, h.checked.left, eq⟩
    ⟨r, h.checked.right, .trans (.symm pair.equal) (.trans eq h.checked.equal)⟩

/-- a computation equation whose right hand side already respects substitution. -/
theorem Linked.compute (sig : Ordered S) (eq : Judg S Γ (.equal t u A))
    (h : Linked S R Γ A u u) (step : ∀ σ, Red S .step (t.subst σ) (u.subst σ)) :
    Linked S R Γ A t u := by
  intro ρ σ τ l r
  exact (h l r).prepend sig (eq.instances sig l l).equal (.step (step σ) (.refl _))

/-- a comparison of two terms which both take one step to related terms. -/
theorem Linked.stepBoth {t' u' : Tm} (sig : Ordered S) (eq : Judg S Γ (.equal t u A))
    (left : Judg S Γ (.equal t t' A)) (h : Linked S R Γ A t' u')
    (one : ∀ σ, Red S .step (t.subst σ) (t'.subst σ))
    (two : ∀ σ, Red S .step (u.subst σ) (u'.subst σ)) : Linked S R Γ A t u := by
  intro ρ σ τ l r
  exact (h l r).contracts (eq.instances sig l r) (left.instances sig l l).equal
    (.step (one σ) (.refl _)) (.step (two τ) (.refl _))

/-- at the empty context a closed expression is unchanged by substitution. -/
theorem Linked.closed (h : Linked S R [] A t u) : Related S R A t u := by
  have d := h (ρ := Tm.var) (σ := Tm.var) (τ := Tm.var) .nil .nil
  simpa only [Tm.subst_var] using d

/-- an interpreted closed definition validates its unfolding in every context. -/
theorem Linked.unfold {g body} (sig : Ordered S) (found : S.definitions g = some (A, body))
    (ca : A.Scoped 0) (cb : body.Scoped 0) (ty : Judg S [] (.typed A (.sort i)))
    (d : Typed S body A) (h : Linked S R [] A body body) :
    Linked S R Γ A (.const g) body := by
  intro ρ σ τ _ _
  rw [closed_subst ca, closed_subst cb]
  exact h.closed.prepend sig (.unfold found ca cb ty d) (.step (.unfold found) (.refl _))

end LambdaP.Full
