/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Iota

/-!
# functions out of a telescope, read through tuples

a function into a product telescope is related to another when every related
tuple of arguments gives related results. the interpretation of the type is
taken from the caller and inverted one binder at a time, so no formation
judgement for the intermediate products is needed.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {A B x y : Tm} {i : Nat} {T : Sem}

/-- every interpreted type reduces to a type former at its own level. -/
theorem Meaning.reduces (m : Meaning S R i A T) : ∃ w, Reduces S A w (.sort i) := by
  cases m <;> exact ⟨_, by assumption⟩

/-- an interpreted type is typed at its level. -/
theorem Meaning.typed (sig : Ordered S) (m : Meaning S R i A T) : Typed S A (.sort i) := by
  obtain ⟨_, r⟩ := m.reduces
  exact (CheckedPair.ofEq sig r.2.2).left

/-- an interpreted type is related to itself at its universe. -/
theorem Meaning.selfRelated (sig : Ordered S) (m : Meaning S R i A T) :
    Related S R (.sort i) A A :=
  CheckedPair.types ⟨m.typed sig, m.typed sig, .reflexive (m.typed sig)⟩ m m

/-- related functions at a marked product telescope, from related tuples.
the test also receives the typed equality of the two applications.
the tuples are checked against the first closing substitution; the second
only records the right hand accumulation. -/
theorem Related.tuples (sig : Ordered S) {ds : List (Bool × Tm)} {B0 : Tm} {σ τ : Sub}
    {u v : Tm}
    (m : Meaning S R i ((pis ds B0).subst σ) T)
    (pair : CheckedPair S ((pis ds B0).subst σ) u v)
    (base : ∀ z z' c c', Tele S (meaningOf S R) (ds.map Prod.snd) σ τ z z' c c' →
      ∀ {n U}, Meaning S R n (B0.subst c) U →
        CheckedPair S (B0.subst c) (LambdaP.Full.apps u (ds.map Prod.fst) z)
          (LambdaP.Full.apps v (ds.map Prod.fst) z') →
        U.rel (LambdaP.Full.apps u (ds.map Prod.fst) z) (LambdaP.Full.apps v (ds.map Prod.fst) z')) :
    Related S R ((pis ds B0).subst σ) u v := by
  induction ds generalizing σ τ u v i T with
  | nil => exact pair.related m (base .nil .nil σ τ .nil m pair)
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    change Related S R (.pi k (A.subst σ) ((pis ds B0).subst σ.up)) u v
    refine Related.function pair (m.selfRelated sig) ?_
    intro x y rel
    cases m with
    | pi r dom left right eq =>
      cases r.fixed trivial
      have entry := rel.atMeaning dom
      have next := left x y entry
      rw [Tm.subst_up_inst] at next
      have eq := Judg.appCong (k := k) pair.equal rel.checked.equal
      rw [Tm.subst_up_inst] at eq ⊢
      refine ih (τ := Sub.cons y τ) next (CheckedPair.ofEq sig eq) ?_
      intro z z' c c' w n U mU pr
      exact base (.cons x z) (.cons y z') c c' (.cons rel.chosen w) mU pr
    | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

end LambdaP.Full
