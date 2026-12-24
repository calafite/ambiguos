/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Open.Tables

/-!
# the fundamental lemma with no totality

every ordered signature interprets all its judgements over every formed context. there is no
hypothesis on the order of tables and families. a typed term is related to itself over its own
context, since variables are blocked terms.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {U : Signature} {S : Place} {p : Primitive} {F : Family} {f o g : Nat} {A b : Tm}

/-- the derivation induction supplies the hypotheses for the next declaration. -/
theorem Operations.interprets (h : Operations U S) (sig : Ground S) (ext : Extends U S) :
    Interprets U S := fun d => d.meaning sig ext h

/-- there are no operations to check in the empty signature. -/
theorem Operations.empty : Operations .empty S := by
  constructor <;> intro _ _ e <;> cases e

/-- a definition inlines its already interpreted kernel body. -/
theorem Operations.define (h : Operations U S) : Operations (U.define g A b) S :=
  ⟨h.family, h.primitive⟩

/-- a higher-order primitive needs nothing besides its definition. -/
theorem Operations.higher {ks : List Bool} (h : Operations U S) :
    Operations (U.callable g ks) S := ⟨h.family, h.primitive⟩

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

/-- the operations of an ordered prefix, with the presentations of its families. -/
theorem _root_.LambdaP.Full.Ordered.openOperations (d : Ordered U) (sig : Ground S)
    (ext : Extends U S) :
    Operations U S ∧ ∀ {f F}, U.families f = some F → Nonempty (Presentation S f F) := by
  induction d with
  | empty => exact ⟨.empty, fun e => by cases e⟩
  | @define V g A b _ fresh _ ih =>
    have old := ih ((Extends.define A b fresh).trans ext)
    exact ⟨old.1.define, old.2⟩
  | higher _ fresh _ _ ih =>
    have old := ih ((Extends.higher _ fresh).trans ext)
    exact ⟨old.1.higher, old.2⟩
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
    exact ⟨old.1.addPrimitive ((TypedTable.of check).model prev.checked sig e sem old.2 found),
      old.2⟩

/-- an ordered signature with a formed context. -/
theorem Ground.of {U : Signature} {Γ : Ctx} (sig : Ordered U) (wf : Formed U Γ) :
    Ground ⟨U, Γ⟩ := ⟨sig.checked, wf⟩

/-- **the fundamental lemma**: an ordered signature interprets all its judgements over every
formed context, with no condition on its tables. -/
theorem _root_.LambdaP.Full.Ordered.openInterprets {U : Signature} {Γ : Ctx} (sig : Ordered U)
    (wf : Formed U Γ) : Interprets U ⟨U, Γ⟩ :=
  (sig.openOperations (S := ⟨U, Γ⟩) (.of sig wf) (.refl U)).1.interprets (.of sig wf) (.refl U)

/-- the variables of the context are related to themselves. -/
theorem Env.identity {U : Signature} {Γ : Ctx} (sig : Ordered U) (wf : Formed U Γ) :
    Env ⟨U, Γ⟩ Γ Tm.var Tm.var := by
  suffices ∀ {Δ : Ctx}, Formed U Δ → ∀ (r : Ren), RenTyped r Δ Γ →
      Env ⟨U, Γ⟩ Δ (fun i => .var (r i)) fun i => .var (r i) from
    this wf (fun i => i) fun _ _ v => by rw [Tm.rename_id]; exact v
  intro Δ formed
  induction formed with
  | nil => intro _ _; exact .nil
  | @cons Δ A i prev ty ih =>
    intro r move
    have base := ih (fun n => r (n + 1)) fun n B v => by
      have h := move _ _ (.there (B := A) v)
      rw [Tm.shift, Tm.rename_rename] at h
      exact h
    have sem : Linked ⟨U, Γ⟩ Δ (.sort i) A A := sig.openInterprets wf ty
    have types := sem base base
    have here : Judg U Γ (.typed (.var (r 0)) (A.subst fun n => .var (r (n + 1)))) := by
      have h := move _ _ (.here (Γ := Δ) (A := A))
      rw [Tm.shift, Tm.rename_rename, rename_eq_subst] at h
      exact .var h
    have pair : CheckedPair ⟨U, Γ⟩ (A.subst fun n => .var (r (n + 1))) (.var (r 0)) (.var (r 0)) :=
      ⟨here, here, .reflexive here⟩
    have arg := pair.blocked types.meanings.1 (var_neutral _).blocked (var_neutral _).blocked
    have out := base.push ⟨i, ty⟩ types arg
    have same : (fun i => Tm.var (r i)) = Sub.cons (.var (r 0)) fun n => .var (r (n + 1)) := by
      funext n; cases n <;> rfl
    rw [same]
    exact out

/-- a typed term is related to itself over its own context. -/
theorem _root_.LambdaP.Full.Judg.openTerm {U : Signature} {Γ : Ctx} {t A : Tm}
    (d : Judg U Γ (.typed t A)) (sig : Ordered U) (wf : Formed U Γ) : Related ⟨U, Γ⟩ A t t := by
  have h : Linked ⟨U, Γ⟩ Γ A t t := sig.openInterprets wf d
  have out := h (.identity sig wf) (.identity sig wf)
  simpa only [Tm.subst_var] using out

/-- typed equal terms are related over their own context. -/
theorem _root_.LambdaP.Full.Judg.openEqual {U : Signature} {Γ : Ctx} {t u A : Tm}
    (d : Judg U Γ (.equal t u A)) (sig : Ordered U) (wf : Formed U Γ) :
    Related ⟨U, Γ⟩ A t u := by
  have h : Linked ⟨U, Γ⟩ Γ A t u := sig.openInterprets wf d
  have out := h (.identity sig wf) (.identity sig wf)
  simpa only [Tm.subst_var] using out

end LambdaP.Full.Open
