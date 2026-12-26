/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Pure.Fundamental

/-!
# canonicity and adequacy of erasure

consistency, disjoint constructors, canonicity at booleans and numerals, and
agreement of a successful erased run with conversion, for closed terms of the
pure target. a typed example with a run shows the hypotheses can be met.
-/

namespace LambdaP.Pure

/-- the empty context is satisfied by every substitution. -/
theorem Valid.empty (σ : Sub) : Valid [] σ := fun _ _ found => by cases found

/-- the empty context needs nothing at run time. -/
theorem Env.empty (marks : List Bool) (σ : Sub) (ρ : Val) : Env marks [] σ ρ :=
  fun _ _ found => by cases found

/-- the semantics of a closed term at a closed type. -/
theorem closed_holds {t A : Tm} {j : Nat} {S : Sem} (derivation : Typed [] t A)
    (type : InterpAt j A S) :
    S.good t ∧ (Erasable [] t → Realises .nil (erase [] t) S t) := by
  have h := (fundamental derivation).at (Valid.empty Tm.var) (j := j) (T := S)
    (by rw [Tm.subst_var]; exact type)
  rw [Tm.subst_var] at h
  exact ⟨h.1, fun erasable => h.2 _ _ erasable (Env.empty _ _ _)⟩

/-- booleans are interpreted. -/
theorem bool_type : InterpAt 0 .bool boolSem := by
  rw [interpAt_eq]; exact .bool (Conv.refl _)

/-- numerals are interpreted. -/
theorem nat_type : InterpAt 0 .nat natSem := by
  rw [interpAt_eq]; exact .nat (Conv.refl _)

/-- **consistency.** the empty type has no closed term. -/
theorem consistent (t : Tm) : ¬ Typed [] t .void := fun derivation =>
  (closed_holds (j := 0) (S := voidSem) derivation
    (by rw [interpAt_eq]; exact .void (Conv.refl _))).1

/-- **canonicity at booleans.** -/
theorem canonicity_bool {t : Tm} (derivation : Typed [] t .bool) :
    Conv t .tt ∨ Conv t .ff :=
  (closed_holds derivation bool_type).1

/-- **canonicity at natural numbers.** -/
theorem canonicity_nat {t : Tm} (derivation : Typed [] t .nat) : NatGood t :=
  (closed_holds derivation nat_type).1

/-- **adequacy of erasure at booleans.** a run which returns the runtime true
forces conversion with true, and one which returns false with false. -/
theorem adequacy_bool {t : Tm} (derivation : Typed [] t .bool) (erasable : Erasable [] t)
    {steps unfoldings : Nat} {value : Val}
    (run : Eval machine .nil (erase [] t) steps unfoldings value) :
    (Conv t .tt ∧ value = .con 1 .nil) ∨ (Conv t .ff ∧ value = .con 0 .nil) :=
  (closed_holds derivation bool_type).2 erasable _ _ _ run

/-- **adequacy of erasure at natural numbers.** the value of a run decodes to
a numeral convertible with the term. -/
theorem adequacy_nat {t : Tm} (derivation : Typed [] t .nat) (erasable : Erasable [] t)
    {steps unfoldings : Nat} {value : Val}
    (run : Eval machine .nil (erase [] t) steps unfoldings value) : NatReal t value :=
  (closed_holds derivation nat_type).2 erasable _ _ _ run

/-- a small closed term: a dropped argument, applied to a dependent
elimination at booleans. -/
def example_term : Tm :=
  .app false (.lam false (.boolElim (.lam true .bool) .ff .tt .tt)) .tt

/-- the constant motive is a family of types. -/
theorem motive_typed (Γ : Ctx) : Typed Γ (.lam true .bool) (.pi true .bool (.sort 0)) :=
  .lam (i := 0) (j := 1) .bool .sort .bool

/-- an application of the constant motive converts to booleans. -/
theorem motive_conv (b : Tm) : Conv (.app true (.lam true .bool) b) .bool :=
  Par.conv (.beta (.bool) (Par.rfl' b))

/-- the example is well typed. -/
theorem example_typed : Typed [] example_term .bool := by
  have at_ : ∀ Γ c, Typed Γ c .bool → Typed Γ c (.app true (.lam true .bool) c) :=
    fun Γ c h => .conv (i := 0) h (motive_conv c).symm
      (.app (B := .sort 0) (motive_typed Γ) h)
  have body : Typed [.bool] (.boolElim (.lam true .bool) .ff .tt .tt) .bool :=
    .conv (i := 0) (.boolElim (i := 0) (motive_typed _)
      (.conv (i := 0) .ff (motive_conv _).symm (.app (B := .sort 0) (motive_typed _) .tt))
      (.conv (i := 0) .tt (motive_conv _).symm (.app (B := .sort 0) (motive_typed _) .ff)) .tt)
      (motive_conv _) .bool
  exact .app (B := .bool) (.lam (i := 0) (j := 0) .bool .bool body) .tt

/-- the example is erasable and runs to false, so adequacy gives a conversion. -/
theorem example_adequate : Conv example_term .ff := by
  have run : Eval machine .nil (erase [] example_term) 1 0 (.con 0 .nil) := by
    refine .caseCon (s₁ := 0) (s₂ := 0) (u₁ := 0) (u₂ := 0) (tag := 1) (fields := .nil)
      (.con .nil) rfl (.con .nil)
  have erasable : Erasable [] example_term := by
    simp [example_term, Erasable]
  rcases adequacy_bool example_typed erasable run with ⟨_, shape⟩ | ⟨conv, _⟩
  · cases shape
  · exact conv

end LambdaP.Pure
