/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Related

/-!
# closing substitutions

each pair of instances of a context entry shares a meaning. the level
witnesses are local to the two instances. functionality supplies the
typed conversion at the level used to form the context.
-/

namespace LambdaP.Full

/-- related closing substitutions, in context order. -/
inductive Env (S : Signature) (R : Runtime) : Ctx → Sub → Sub → Prop where
  | nil {σ τ} : Env S R [] σ τ
  | cons {Γ σ τ A i j T a b} : Env S R Γ σ τ → IsType S Γ A →
      Meaning S R i (A.subst σ) T → Meaning S R j (A.subst τ) T →
      El S T (A.subst σ) a b → Env S R (A :: Γ) (Sub.cons a σ) (Sub.cons b τ)

variable {S : Signature} {R : Runtime} {Γ : Ctx} {σ τ ρ : Sub} {A a b : Tm}

/-- the underlying context of a closing substitution is formed. -/
theorem Env.formed (h : Env S R Γ σ τ) : Formed S Γ := by
  induction h with
  | nil => exact .nil
  | cons _ ty _ _ _ ih => obtain ⟨_, d⟩ := ty; exact .cons ih d

/-- the first substitution respects every lookup. -/
theorem Env.typed (h : Env S R Γ σ τ) : SubTyped S σ Γ [] := by
  induction h with
  | nil => exact .empty
  | cons _ _ _ _ e ih => exact ih.cons e.1

/-- the two substitutions are judgementally equal on variables. -/
theorem Env.equal (h : Env S R Γ σ τ) : SubEqual S σ τ Γ [] := by
  induction h with
  | nil => exact .empty
  | cons _ _ _ _ e ih => exact ih.cons e.2.2.1

/-- equality of instances of an open type. -/
theorem Env.types (h : Env S R Γ σ τ) (ty : IsType S Γ A) :
    ∃ i, Equal S (A.subst σ) (A.subst τ) (.sort i) := by
  obtain ⟨i, d⟩ := ty
  exact ⟨i, d.functional h.typed h.equal⟩

/-- reversing a substitution pair converts each entry to the other base. -/
theorem Env.symm (h : Env S R Γ σ τ) : Env S R Γ τ σ := by
  induction h with
  | nil => exact .nil
  | cons prev ty left right e ih =>
      obtain ⟨_, eq⟩ := prev.types ty
      exact .cons ih ty right left ((left.per.flip e).convert eq)

/-- substitution pairs compose using uniqueness at the intermediate type. -/
theorem Env.trans (h : Env S R Γ σ τ) : ∀ {ρ}, Env S R Γ τ ρ → Env S R Γ σ ρ := by
  induction h with
  | nil => intro _ _; exact .nil
  | @cons Γ σ τ A i j T a b prev ty left middle e ih =>
      intro ρ k
      generalize base : Sub.cons b τ = input at k
      cases k with
      | @cons _ u v _ _ _ _ c d rest _ middle' right e' =>
          have head : b = c := congrFun base 0
          subst c
          have tail : τ = u := funext fun n =>
            congrFun base (n + 1)
          subst u
          cases middle.unique middle'
          obtain ⟨_, eq⟩ := prev.types ty
          exact .cons (ih rest) ty left right (left.per.chain e (e'.convert (.symm eq)))

/-- each left environment is related to itself. -/
theorem Env.left (h : Env S R Γ σ τ) : Env S R Γ σ σ := h.trans h.symm

/-- each right environment is related to itself. -/
theorem Env.right (h : Env S R Γ σ τ) : Env S R Γ τ τ := h.symm.left

/-- extend using the relation at a universe and at the decoded domain. -/
theorem Env.push {i} (h : Env S R Γ σ τ) (ty : IsType S Γ A)
    (domain : Related S R (.sort i) (A.subst σ) (A.subst τ))
    (arg : Related S R (A.subst σ) a b) :
    Env S R (A :: Γ) (Sub.cons a σ) (Sub.cons b τ) := by
  obtain ⟨_, left, right⟩ := domain.decode
  exact .cons h ty left right (arg.atMeaning left)

/-- semantic lookup, with the type read in the first environment. -/
theorem Env.lookup (h : Env S R Γ σ τ) {n} (v : Lookup Γ n A) :
    Related S R (A.subst σ) (σ n) (τ n) := by
  induction h generalizing n A with
  | nil => cases v
  | cons _ _ m _ e ih =>
      cases v with
      | here => rw [Tm.shift_subst_cons]; exact ⟨_, _, m, e⟩
      | there w => rw [Tm.shift_subst_cons]; exact ih w

/-- two closing substitutions with a common base supply both terms
at the type of the base variable. -/
theorem Env.variable (h : Env S R Γ ρ σ) (k : Env S R Γ ρ τ) {n} (v : Lookup Γ n A) :
    Related S R (A.subst ρ) (σ n) (τ n) := (h.lookup v).symm.trans (k.lookup v)

/-- the syntactic part for any open equality at related environments. -/
theorem Judg.instances (d : Judg S Γ (.equal a b A)) (sig : Ordered S)
    (h : Env S R Γ ρ σ) (k : Env S R Γ ρ τ) :
    CheckedPair S (A.subst ρ) (a.subst σ) (b.subst τ) := by
  obtain ⟨left, right, _⟩ := d.endpoints sig h.formed
  exact .ofEq sig (.trans (.symm (left.functional h.typed h.equal))
    (.trans (d.subst h.typed) (right.functional k.typed k.equal)))

end LambdaP.Full
