/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Witness
import LambdaP.Full.BoolAdequacy

/-!
# observation types and decodings along definitions

an observation type of the pure base is an observation type of every pure extension, and a
decoding at the base is a decoding in every pure extension: a constructor tree of the extension is
convertible to the tree with its definitions replaced, which has the same retained tags. the
booleans of a base with the kernel claims have a decoding.
-/

set_option autoImplicit false

namespace LambdaP.Full

open PlainExamples

variable {S T : Signature} {κ : Closing}

/-- **an observation type of a signature is one in every extension.** -/
theorem Observation.extend {A : Tm} (h : Observation S A) (ext : Extends S T) :
    Observation T A :=
  ⟨⟨_, h.1.choose_spec.extend ext⟩, h.2.extend ext⟩

/-- a constructor tree stays one when constants are replaced in it. -/
theorem CtorTree.close {m : Option (List Bool)} {t : Tm} (h : CtorTree T m t)
    (fam : S.families = T.families) (κ : Closing) : CtorTree S m (t.close κ) := by
  induction h with
  | lit => exact .lit
  | con found mem ctor _ ih => exact .con (fam ▸ found) mem ctor ih
  | nil => exact .nil
  | keep _ _ a b => exact .keep a b
  | skip _ b => exact .skip b

/-- the way in which the parts of a constructor tree are erased. -/
def treeMode : Option (List Bool) → Output
  | none => .term
  | some ks => .fields ks

/-- the retained part of a constructor tree has no constant, so its erasure is not changed. -/
theorem CtorTree.erase_close {m : Option (List Bool)} {t : Tm} (h : CtorTree T m t)
    (fam : S.families = T.families) (κ : Closing) (names : Nat → Name) (ρ : Layout) :
    eraseWith S names ρ (treeMode m) (t.close κ) = eraseWith T names ρ (treeMode m) t := by
  induction h with
  | lit => rfl
  | con found mem ctor _ ih =>
    simp only [treeMode] at ih
    simp only [treeMode, Tm.close, eraseWith, fam, found, mem, ctor, Option.bind_eq_bind,
      Option.bind_some, ih]
  | nil => rfl
  | keep _ _ a b =>
    simp only [treeMode] at a b
    simp only [treeMode, Tm.close, eraseWith, a, b]
  | skip _ b =>
    simp only [treeMode] at b
    simp only [treeMode, Tm.close, eraseWith, b]

/-- **a decoding of a signature is a decoding of every signature with more definitions.** the type
belongs to the smaller signature. -/
theorem Decoding.define {A : Tm} {quote : Val → Tm} (h : Decoding S A quote) (sig : Ordered S)
    (d : DefinesOver S T) (type : IsType S [] A) : Decoding T A quote := by
  intro C v tree typed retained
  obtain ⟨κ, keep, elim, unfolds⟩ := d.eliminate sig
  have fam : S.families = T.families := d.tables.1.symm
  have small := elim.pure typed
  simp only [Form.close] at small
  rw [show A.close κ = A from type.choose_spec.fixed keep] at small
  have same : retainedTree S (C.close κ) = some v := by
    unfold retainedTree erase at *
    rw [show eraseWith S totalName .openVars .term (C.close κ) = _ from
      tree.erase_close fam κ totalName .openVars]
    exact retained
  exact .trans ((h _ v (tree.close fam κ) small same).extend d.extends)
    (.symm (unfolds.judg typed))

/-- the retained tree of a constructor of the booleans is its tag, in every signature with the
booleans. -/
theorem boolRetained (found : S.families 0 = some boolFamily) (c : Nat) (small : c < 2) :
    retainedTree S (.con 0 0 c .nil .nil) = some (.con (tag 0 0 c) .nil) := by
  match c, small with
  | 0, _ =>
    simp only [retainedTree, erase, eraseWith, found, boolFamily]
    rfl
  | 1, _ =>
    simp only [retainedTree, erase, eraseWith, found, boolFamily]
    rfl

/-- **canonicity at the booleans** in every signature with the booleans and the kernel claims. -/
theorem PureKernel.bool (h : PureKernel S) (found : S.families 0 = some boolFamily) {b : Tm}
    (d : Typed S b boolType) :
    Reduces S b (.con 0 0 0 .nil .nil) boolType ∨ Reduces S b (.con 0 0 1 .nil .nil) boolType := by
  obtain ⟨F, M, C, c, p₁, a₁, found', member, ctor, r⟩ := h.canonical d
  rw [found] at found'
  cases found'
  simp [boolFamily] at member
  subst member
  obtain ⟨dp, da⟩ := r.2.1.conInv found rfl ctor
  have hp : p₁ = .nil := dp.fields_nil
  match c, ctor with
  | 0, ctor =>
    simp at ctor
    subst ctor
    have ha : a₁ = .nil := da.fields_nil
    subst hp ha
    exact .inl r
  | 1, ctor =>
    simp at ctor
    subst ctor
    have ha : a₁ = .nil := da.fields_nil
    subst hp ha
    exact .inr r
  | c + 2, ctor => simp at ctor

/-- **the booleans have a decoding** in every signature with the booleans and the kernel claims. -/
theorem PureKernel.boolDecoding (h : PureKernel S) (found : S.families 0 = some boolFamily) :
    Decoding S boolType boolQuote := by
  intro C v tree ty rt
  have value : C.IsValue := by cases tree <;> trivial
  rcases h.bool found ty with r | r
  · have e := r.1.of_value value
    subst e
    rw [boolRetained found 0 (by decide)] at rt
    cases rt
    have : boolQuote (.con (tag 0 0 0) .nil) = .con 0 0 0 .nil .nil := by
      simp [boolQuote, tag, code]
    rw [this]
    exact .reflexive ty
  · have e := r.1.of_value value
    subst e
    rw [boolRetained found 1 (by decide)] at rt
    cases rt
    have : boolQuote (.con (tag 0 0 1) .nil) = .con 0 0 1 .nil .nil := by
      simp [boolQuote]
    rw [this]
    exact .reflexive ty

/-- **the booleans are an observation type** in every signature which declares them. -/
theorem boolObservation (found : S.families 0 = some boolFamily) : Observation S boolType := by
  have type : ∀ Γ, Judg S Γ (.typed boolType (.sort 0)) :=
    fun _ => (bool_checked S).form found rfl .nil .nil
  refine ⟨⟨0, type []⟩, fun _ A => A = boolType, ?_, rfl⟩
  intro Γ A h
  subst h
  refine .inr ⟨0, boolFamily, 0, ⟨[], [⟨[], .nil⟩, ⟨[], .nil⟩]⟩, .nil, .nil, found, rfl,
    .reflexive (type Γ), ?_⟩
  intro C hC before a after e
  simp at hC
  rcases hC with rfl | rfl <;> exact Examples.no_split e

end LambdaP.Full
