/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Tables

/-!
# the fundamental lemma with no totality

every layered signature interprets all its judgements. there is no hypothesis on the tables, so the
interpretation exists for every ordered signature and for its extensions by partial tables.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {U S : Signature} {p : Primitive} {F : Family} {f o g : Nat} {A b : Tm}

/-- the derivation induction supplies the hypotheses for the next declaration. -/
theorem Operations.interprets (h : Operations U S) (sig : CheckedTables S) (ext : Extends U S) :
    Interprets U S := fun d => d.meaning sig ext h

/-- there are no operations to check in the empty signature. -/
theorem Operations.empty : Operations .empty S := by
  constructor <;> intro _ _ e <;> cases e

/-- a definition inlines its already interpreted kernel body. -/
theorem Operations.define (h : Operations U S) : Operations (U.define g A b) S :=
  ⟨h.family, h.primitive⟩

/-- extend a prefix by one family model. -/
theorem Operations.addFamily (h : Operations U S) (m : FamilyModel S f F) :
    Operations (U.family f F) S := by
  refine ⟨?_, h.primitive⟩
  intro i I found
  change insertAt _ _ _ _ = _ at found
  unfold insertAt at found
  split at found
  · subst i; cases found; exact m
  · exact h.family found

/-- extend a prefix by one interpreted atomic operation. -/
theorem Operations.addPrimitive (h : Operations U S) (m : TableModel S o p) :
    Operations (U.operation o p) S := by
  refine ⟨h.family, ?_⟩
  intro i q found
  change insertAt _ _ _ _ = _ at found
  unfold insertAt at found
  split at found
  · subst i; cases found; exact fun {_ _ _} args pair => m args pair
  · exact fun {_ _ _} args pair => h.primitive found args pair

/-- the operations of a layered prefix, with the presentations of its families. -/
theorem Layered.operations (d : Layered U) (sig : CheckedTables S) (ext : Extends U S) :
    Operations U S ∧ ∀ {f F}, U.families f = some F → Nonempty (Presentation S f F) := by
  induction d with
  | empty => exact ⟨.empty, fun e => by cases e⟩
  | @define V g A b _ fresh _ ih =>
    have old := ih ((Extends.define A b fresh).trans ext)
    exact ⟨old.1.define, old.2⟩
  | @family V f F prev fresh check ih =>
    have e := (Extends.family F fresh).trans ext
    have old := ih e
    have sem : Interprets V S := old.1.interprets sig e
    have found : S.families f = some F := ext.families (by simp [Signature.family, insertAt])
    refine ⟨old.1.addFamily (check.openModel sig e sem found), ?_⟩
    intro i I here
    change insertAt _ _ _ _ = _ at here
    unfold insertAt at here
    split at here
    · subst i; cases here; exact check.presented e sem found
    · exact old.2 here
  | @operation V o p prev fresh check ih =>
    have e := (Extends.operation p fresh).trans ext
    have old := ih e
    have found : S.primitives o = some p := ext.primitives (by simp [Signature.operation, insertAt])
    have sem : Interprets V S := old.1.interprets sig e
    exact ⟨old.1.addPrimitive (check.model prev.checked sig e sem old.2 found), old.2⟩

/-- **the fundamental lemma**: a layered signature interprets all its judgements. -/
theorem Layered.interprets (sig : Layered S) : Interprets S S :=
  (sig.operations sig.checked (.refl S)).1.interprets sig.checked (.refl S)

/-- every family of a layered signature is presented in its interpretation. -/
theorem Layered.presentation (sig : Layered S) (found : S.families f = some F) :
    Nonempty (Presentation S f F) := (sig.operations sig.checked (.refl S)).2 found

end LambdaP.Full.Open
