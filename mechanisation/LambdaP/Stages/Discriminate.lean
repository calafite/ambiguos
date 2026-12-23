/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Unrolling

/-!
# the two booleans are different

a closed function which sends a proof of `Id Bool False True` to the empty type, in every signature
with the booleans. it transports a literal along the proof, in a family of types defined by
elimination on the booleans.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {S : Signature} {Γ : Ctx}

/-- the motive which sends every boolean to a universe. -/
abbrev universeMotive : Tm := .lam true boolType (.sort 0)

/-- the type of literals at `False` and the empty type at `True`. -/
abbrev separator (t : Tm) : Tm :=
  .elim 0 0 .nil (.cons universeMotive .nil) (.cons .litTy (.cons .void .nil)) .nil t

/-- the booleans and their constructors in a signature which declares them. -/
theorem boolRules (found : S.families 0 = some boolFamily) (Γ : Ctx) :
    Judg S Γ (.typed boolType (.sort 0)) ∧ Judg S Γ (.typed truth boolType) ∧
      Judg S Γ (.typed falsity boolType) := by
  have type : Judg S Γ (.typed boolType (.sort 0)) :=
    (bool_checked S).form found rfl .nil .nil
  exact ⟨type, .con (F := boolFamily) (C := ⟨[], .nil⟩) found rfl rfl .nil .nil type,
    .con (F := boolFamily) (C := ⟨[], .nil⟩) found rfl rfl .nil .nil type⟩

/-- the motive computes to the universe. -/
theorem universeMotive_at (found : S.families 0 = some boolFamily) {t : Tm}
    (h : Judg S Γ (.typed t boolType)) :
    Judg S Γ (.equal (.app true universeMotive t) (.sort 0) (.sort 1)) :=
  .beta (B := .sort 1) (boolRules found _).1 .sort .sort h

/-- the separator is a type at every boolean. -/
theorem separator_type (found : S.families 0 = some boolFamily) {t : Tm}
    (h : Judg S Γ (.typed t boolType)) : Judg S Γ (.typed (separator t) (.sort 0)) := by
  obtain ⟨type, yes, no⟩ := boolRules found Γ
  refine .conv ?_ (universeMotive_at found h)
  exact .elim (F := boolFamily) (l := 1) (motive := universeMotive) found rfl rfl .nil
    (.cons (.lam type .sort .sort) .nil)
    (.cons (.conv .litTy (.symm (universeMotive_at found no)))
      (.cons (.conv .void (.symm (universeMotive_at found yes))) .nil)) .nil h

/-- the separator at `False` is the type of literals. -/
theorem separator_false (found : S.families 0 = some boolFamily) :
    Judg S Γ (.equal (separator falsity) .litTy (.sort 0)) := by
  obtain ⟨type, yes, no⟩ := boolRules found Γ
  exact .iota (F := boolFamily) (C := ⟨[], .nil⟩) (method := .litTy) found rfl rfl rfl trivial
    trivial (separator_type found no) .litTy

/-- the separator at `True` is the empty type. -/
theorem separator_true (found : S.families 0 = some boolFamily) :
    Judg S Γ (.equal (separator truth) .void (.sort 0)) := by
  obtain ⟨type, yes, no⟩ := boolRules found Γ
  exact .iota (F := boolFamily) (C := ⟨[], .nil⟩) (method := .void) found rfl rfl rfl trivial
    trivial (separator_type found yes) .void

/-- the motive of the transport. -/
abbrev separatorMotive : Tm :=
  .lam true boolType (.lam true (.id boolType falsity (.var 0)) (separator (.var 1)))

/-- the function which refutes the equality of the booleans. -/
abbrev refute : Tm :=
  .lam true (.id boolType falsity truth)
    (.jElim boolType falsity separatorMotive (.lit 0) truth (.var 0))

/-- the motive of the transport is typed. -/
theorem separatorMotive_typed (found : S.families 0 = some boolFamily) :
    Judg S Γ (.typed separatorMotive (.pi true boolType
      (.pi true (.id boolType falsity (.var 0)) (.sort 0)))) := by
  have rules := boolRules found
  have statement : Judg S (boolType :: Γ) (.typed (.id boolType falsity (.var 0)) (.sort 0)) :=
    .id (rules _).1 (rules _).2.2 (.var .here)
  exact .lam (rules _).1 (.pi (i := 0) (j := 1) statement .sort)
    (.lam statement .sort (separator_type found (.var (.there .here))))

/-- the motive of the transport computes at a constructor and a proof. -/
theorem separatorMotive_at (found : S.families 0 = some boolFamily) (c : Nat) {q : Tm}
    (hc : Judg S Γ (.typed (.con 0 0 c .nil .nil) boolType))
    (hq : Judg S Γ (.typed q (.id boolType falsity (.con 0 0 c .nil .nil)))) :
    Judg S Γ (.equal (.app true (.app true separatorMotive (.con 0 0 c .nil .nil)) q)
      (separator (.con 0 0 c .nil .nil)) (.sort 0)) := by
  have rules := boolRules found
  have statement : ∀ Δ, Judg S (boolType :: Δ)
      (.typed (.id boolType falsity (.var 0)) (.sort 0)) :=
    fun _ => .id (rules _).1 (rules _).2.2 (.var .here)
  have first : Judg S Γ (.equal (.app true separatorMotive (.con 0 0 c .nil .nil))
      (.lam true (.id boolType falsity (.con 0 0 c .nil .nil)) (separator (.con 0 0 c .nil .nil)))
      (.pi true (.id boolType falsity (.con 0 0 c .nil .nil)) (.sort 0))) :=
    .beta (B := .pi true (.id boolType falsity (.var 0)) (.sort 0)) (rules _).1
      (.pi (i := 0) (j := 1) (statement _) .sort)
      (.lam (statement _) .sort (separator_type found (.var (.there .here)))) hc
  have hc' : Judg S (.id boolType falsity (.con 0 0 c .nil .nil) :: Γ)
      (.typed (.con 0 0 c .nil .nil) boolType) := hc.weaken _
  exact .trans (.appCong (B := .sort 0) first (.reflexive hq))
    (.beta (B := .sort 0) (.id (rules _).1 (rules _).2.2 hc) .sort (separator_type found hc') hq)

/-- **the booleans are different**: a closed function from `Id Bool False True` to the empty type. -/
theorem refute_typed (found : S.families 0 = some boolFamily) :
    Judg S Γ (.typed refute (.pi true (.id boolType falsity truth) .void)) := by
  have rules := boolRules found
  have statement : Judg S Γ (.typed (.id boolType falsity truth) (.sort 0)) :=
    .id (rules _).1 (rules _).2.2 (rules _).2.1
  refine .lam statement .void ?_
  have proof : Judg S (.id boolType falsity truth :: Γ)
      (.typed (.var 0) (.id boolType falsity truth)) := .var .here
  have base : Judg S (.id boolType falsity truth :: Γ) (.typed (.lit 0)
      (.app true (.app true separatorMotive falsity) (.refl boolType falsity))) :=
    .conv .lit (.symm (.trans (separatorMotive_at found 0 (rules _).2.2
      (.refl (rules _).1 (rules _).2.2)) (separator_false found)))
  exact .conv (.jElim (rules _).1 (rules _).2.2 (rules _).2.1 proof (separatorMotive_typed found)
    base) (.trans (separatorMotive_at found 1 (rules _).2.1 proof) (separator_true found))

end LambdaP.Full.Stages
