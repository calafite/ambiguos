/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Pure.Reduction

/-!
# typing

the pure target with untyped conversion. universes are predicative and not
cumulative.
-/

namespace LambdaP.Pure

/-- typing contexts, the innermost variable first. -/
abbrev Ctx := List Tm

/-- the type of a variable, moved into the whole context. -/
inductive Lookup : Ctx → Nat → Tm → Prop where
  | here {Γ A} : Lookup (A :: Γ) 0 A.shift
  | there {Γ n A B} : Lookup Γ n A → Lookup (B :: Γ) (n + 1) A.shift

/-- the type of the successor method of natural number elimination. -/
def succType (motive : Tm) : Tm :=
  .pi true .nat (.pi true (.app true motive.shift (.var 0))
    (.app true motive.shift.shift (.succ (.var 1))))

/-- the type of the step of tree elimination. -/
def stepType (motive labels arities : Tm) : Tm :=
  .pi true labels
    (.pi true (.pi true (.app true arities.shift (.var 0))
        (.wty labels.shift.shift arities.shift.shift))
      (.pi true (.pi true (.app true arities.shift.shift (.var 1))
          (.app true motive.shift.shift.shift (.app true (.var 1) (.var 0))))
        (.app true motive.shift.shift.shift (.sup (.var 2) (.var 1)))))

/-- the typing judgement. -/
inductive Typed : Ctx → Tm → Tm → Prop where
  | var {Γ n A} : Lookup Γ n A → Typed Γ (.var n) A
  | sort {Γ i} : Typed Γ (.sort i) (.sort (i + 1))
  | pi {Γ k A B i j} : Typed Γ A (.sort i) → Typed (A :: Γ) B (.sort j) →
      Typed Γ (.pi k A B) (.sort (max i j))
  | lam {Γ k A b B i j} : Typed Γ A (.sort i) → Typed (A :: Γ) B (.sort j) →
      Typed (A :: Γ) b B → Typed Γ (.lam k b) (.pi k A B)
  | app {Γ k f a A B} : Typed Γ f (.pi k A B) → Typed Γ a A →
      Typed Γ (.app k f a) (B.inst a)
  | letE {Γ k a A b B i} : Typed Γ A (.sort i) → Typed Γ a A → Typed (A :: Γ) b B →
      Typed Γ (.letE k a b) (B.inst a)
  | bool {Γ} : Typed Γ .bool (.sort 0)
  | tt {Γ} : Typed Γ .tt .bool
  | ff {Γ} : Typed Γ .ff .bool
  | boolElim {Γ P t f b i} : Typed Γ P (.pi true .bool (.sort i)) →
      Typed Γ t (.app true P .tt) → Typed Γ f (.app true P .ff) → Typed Γ b .bool →
      Typed Γ (.boolElim P t f b) (.app true P b)
  | nat {Γ} : Typed Γ .nat (.sort 0)
  | zero {Γ} : Typed Γ .zero .nat
  | succ {Γ n} : Typed Γ n .nat → Typed Γ (.succ n) .nat
  | natElim {Γ P z s n i} : Typed Γ P (.pi true .nat (.sort i)) →
      Typed Γ z (.app true P .zero) → Typed Γ s (succType P) → Typed Γ n .nat →
      Typed Γ (.natElim P z s n) (.app true P n)
  | void {Γ} : Typed Γ .void (.sort 0)
  | abort {Γ e A i} : Typed Γ e .void → Typed Γ A (.sort i) → Typed Γ (.abort e) A
  | id {Γ A x y i} : Typed Γ A (.sort i) → Typed Γ x A → Typed Γ y A →
      Typed Γ (.id A x y) (.sort i)
  | refl {Γ x A i} : Typed Γ A (.sort i) → Typed Γ x A → Typed Γ (.refl x) (.id A x x)
  | jElim {Γ P d q A x y i j} : Typed Γ A (.sort i) → Typed Γ x A → Typed Γ y A →
      Typed Γ q (.id A x y) →
      Typed Γ P (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) →
      Typed Γ d (.app true (.app true P x) (.refl x)) →
      Typed Γ (.jElim P d q) (.app true (.app true P y) q)
  | wty {Γ A B i j} : Typed Γ A (.sort i) → Typed Γ B (.pi true A (.sort j)) →
      Typed Γ (.wty A B) (.sort (max i j))
  | sup {Γ A B a f i j} : Typed Γ A (.sort i) → Typed Γ B (.pi true A (.sort j)) →
      Typed Γ a A → Typed Γ f (.pi true (.app true B a) (.wty A.shift B.shift)) →
      Typed Γ (.sup a f) (.wty A B)
  | wElim {Γ A B P s w i j l} : Typed Γ A (.sort i) → Typed Γ B (.pi true A (.sort j)) →
      Typed Γ P (.pi true (.wty A B) (.sort l)) → Typed Γ s (stepType P A B) →
      Typed Γ w (.wty A B) → Typed Γ (.wElim P s w) (.app true P w)
  | conv {Γ t A B i} : Typed Γ t A → Conv A B → Typed Γ B (.sort i) → Typed Γ t B

end LambdaP.Pure
