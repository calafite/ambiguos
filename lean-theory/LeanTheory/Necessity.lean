/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Abstraction
import LeanTheory.Choice

/-!
# an interpretation is necessary

let the base have existence and choice, and let the inert declarations have no universe parameters.
if the extension is conservative, then the declarations have an interpretation. the proof closes a
proposition over the constants by one existential quantifier for each of them, moves its proof to the
base by conservativity, and takes the terms out again by choice.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- the main step. each proposition `P` over the extension has a closure `Q` over the base. a proof
of `P` over any larger environment gives one of `Q`, and a proof of `Q` over the base gives an
interpretation, with a proof of the translation of `P`. -/
theorem closure {E B : VEnv} {Δ : List VConstVal} (base : E.Ordered) (choice : HasChoice E)
    (ext : Extends E Δ B) (monomorphic : ∀ c ∈ Δ, c.uvars = 0) :
    ∀ P, B.HasType 0 [] P (.sort .zero) → ∃ Q, E.HasType 0 [] Q (.sort .zero) ∧
      (∀ C, B ≤ C → C.Ordered → (∃ p, C.HasType 0 [] p P) → ∃ q, C.HasType 0 [] q Q) ∧
      ((∃ q, E.HasType 0 [] q Q) →
        ∃ s, Interpretation E Δ s ∧ ∃ p, E.HasType 0 [] p (interp s P)) := by
  induction ext with
  | nil =>
    exact fun P type => ⟨P, type, fun _ _ _ => id, fun proof => ⟨_, .nil, by
      rw [interp_empty]; exact proof⟩⟩
  | @cons Δ B B' c ext wf add ih =>
    intro P type
    obtain ⟨⟨n, A⟩, name⟩ := c
    cases (monomorphic _ (.head _) : n = 0)
    have ih := ih fun d mem => monomorphic d (.tail _ mem)
    have ordered := ext.ordered base
    have ordered' : B'.Ordered := .const ordered wf add
    have here : B'.constants name = some ⟨0, A⟩ := addConst_self add
    have known := (known_closed ordered' type).1
    have bound : P.ClosedN := type.closedN ordered' trivial
    obtain ⟨u, formed⟩ := wf
    replace formed : B.HasType 0 [] A (.sort u) := formed
    have level : u.WF 0 := IsDefEq.sort_r ordered (Γ := []) trivial formed
    -- the proposition with a variable for the last constant
    have body : B.HasType 0 [A] (abstract name P 0) (.sort .zero) :=
      abstraction ordered ⟨u, formed⟩ add type
    have property : B.HasType 0 [] (.lam A (abstract name P 0)) (.forallE A (.sort .zero)) :=
      .lam formed body
    obtain ⟨Q, closed, into, out⟩ :=
      ih _ ((choice.mono ext.le).ex_closed level ordered formed property)
    refine ⟨Q, closed, fun C le ord proof => ?_, fun proof => ?_⟩
    · -- the constant itself is the witness
      have le' := (addConst_le add).trans le
      obtain ⟨p, proof⟩ := proof
      have witness : C.HasType 0 [] (.const name []) A := by
        have same : A.instL [] = A := (IsDefEq.levelWF formed trivial).1.instL_id
        have h := HasType.const (Γ := []) (U := 0) (ls := []) (le.constants here) nofun rfl
        exact same ▸ h
      have back : (abstract name P 0).inst (.const name []) = P := by
        have h := abstract_interp here (s := .empty) nofun (t := .const name []) trivial rfl
          known bound
        rwa [interp_empty, interp_self here known] at h
      have step := IsDefEq.beta (body.mono le') witness
      rw [back] at step
      exact into C le' ord ((choice.mono (ext.le.trans le')).intro_closed level ord
        (formed.mono le') (property.mono le') witness (.defeqDF step.symm proof))
    · -- choice gives the term of the last constant
      obtain ⟨s, before, q, proof⟩ := out proof
      have T := before.translation ext base
      have formed' : E.HasType 0 [] (interp s A) (.sort u) := T.isDefEq base formed
      have body' : E.HasType 0 [interp s A] (interp s (abstract name P 0)) (.sort .zero) :=
        T.isDefEq base body
      have property' : E.HasType 0 [] (.lam (interp s A) (interp s (abstract name P 0)))
          (.forallE (interp s A) (.sort .zero)) := .lam formed' body'
      have fixed : interp s (exist u A (.lam A (abstract name P 0))) =
          exist u (interp s A) (.lam (interp s A) (interp s (abstract name P 0))) := by
        simp only [exist, interp, before.keep ext choice.ex]
      rw [fixed] at proof
      have term := choice.choose_closed level base formed' property' proof
      obtain ⟨r, holds⟩ := choice.spec_closed level base formed' property' proof
      have step := IsDefEq.beta body' term
      rw [abstract_interp here (before.closing base) (term.closedN base trivial)
        ((IsDefEq.levelWF term trivial).1.instL_id (U := 0)) known bound] at step
      exact ⟨_, .cons (c := ⟨⟨0, A⟩, name⟩) before term, r, .defeqDF step holds⟩

/-- **theorem 2 of the paper (necessity)**. let the base have existence and choice, and let no
declaration have universe parameters. if every proposition of the base which is provable in the
extension is provable in the base, then the declarations have an interpretation in the base. only
propositions and proofs with no universe parameters are used. -/
theorem necessity {E B : VEnv} {Δ : List VConstVal} (base : E.Ordered) (choice : HasChoice E)
    (ext : Extends E Δ B) (monomorphic : ∀ c ∈ Δ, c.uvars = 0) (conservative : Conservative E B 0) :
    ∃ s, Interpretation E Δ s := by
  have large := choice.mono ext.le
  obtain ⟨Q, type, into, out⟩ := closure base choice ext monomorphic (.const `True [])
    (HasType.const large.truth nofun rfl)
  have proof := into B .rfl (ext.ordered base) 
    ⟨_, HasType.const (ls := []) large.trivial nofun rfl⟩
  obtain ⟨s, h, _⟩ := out (conservative Q type proof)
  exact ⟨s, h⟩

/-- the remark after theorem 2: over a base with choice, a finite sequence of declarations without
universe parameters is conservative exactly when it has an interpretation. -/
theorem conservative_iff {E B : VEnv} {Δ : List VConstVal} (base : E.Ordered)
    (choice : HasChoice E) (ext : Extends E Δ B) (monomorphic : ∀ c ∈ Δ, c.uvars = 0) :
    Conservative E B 0 ↔ ∃ s, Interpretation E Δ s :=
  ⟨necessity base choice ext monomorphic, fun ⟨_, h⟩ => h.conservative ext base 0⟩

end LeanTheory
