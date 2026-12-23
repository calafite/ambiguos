/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PlainModel

/-!
# the kernel half of the canonicity theorem

the paper's theorem on the pure target says that the target is consistent, has disjoint
constructors and has canonicity at data types, and then adds adequacy of erasure at observation
types. the first three claims only use the interpretation of kernel judgements. they are proved
here for every interpreted signature, and so for every signature whose tree condition is
discharged, in particular the plain signatures. adequacy of erasure needs the realisation of
runtime values by the model, which is not proved.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {f j c c' : Nat} {p p' q ix a a' b : Tm}

/-- **disjoint constructors**: convertible constructors of one member have the same number. -/
theorem Interprets.disjoint (h : Interprets S S R)
    (d : Equal S (.con f j c p a) (.con f j c' p' a') (.data f j q ix)) : c = c' := by
  obtain ⟨_, _, m, e⟩ := h.equality d
  cases m with
  | data _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, rel⟩ := e
    cases rel with
    | value _ _ _ _ r₁ r₂ _ _ _ =>
      cases r₁.fixed trivial
      cases r₂.fixed trivial
      rfl
  | sort r | void r | litTy r | id r | pi r => cases r.fixed trivial

/-- **canonicity at data types**: a closed term of a member reduces to a constructor of it. -/
theorem Interprets.dataCanonical (h : Interprets S S R) (d : Typed S b (.data f j p ix)) :
    ∃ F M C c p₁ a₁, S.families f = some F ∧ F.members[j]? = some M ∧ M.ctors[c]? = some C ∧
      Reduces S b (.con f j c p₁ a₁) (.data f j p ix) := by
  obtain ⟨_, _, m, e⟩ := h.term d
  cases m with
  | data r found _ _ _ _ _ _ _ =>
    cases r.fixed trivial
    obtain ⟨_, _, _, rel⟩ := e
    cases rel with
    | value member ctor _ _ r₁ _ _ _ _ => exact ⟨_, _, _, _, _, _, found, member, ctor, r₁⟩
  | sort r | void r | litTy r | id r | pi r => cases r.fixed trivial

/-- the three kernel claims of the canonicity theorem. -/
structure PureKernel (S : Signature) : Prop where
  /-- no closed term has the empty type. -/
  consistent : ∀ {b}, ¬ Typed S b .void
  /-- convertible constructors of one member are equal constructors. -/
  disjoint : ∀ {f j c c' p p' q ix a a'},
    Equal S (.con f j c p a) (.con f j c' p' a') (.data f j q ix) → c = c'
  /-- every closed term of a member reduces to one of its constructors. -/
  canonical : ∀ {f j b p ix}, Typed S b (.data f j p ix) →
    ∃ F M C c p₁ a₁, S.families f = some F ∧ F.members[j]? = some M ∧ M.ctors[c]? = some C ∧
      Reduces S b (.con f j c p₁ a₁) (.data f j p ix)

/-- every interpreted signature has the kernel claims. -/
theorem Interprets.pureKernel (h : Interprets S S R) : PureKernel S :=
  ⟨fun d => h.consistent d, h.disjoint, h.dataCanonical⟩

/-- an ordered signature whose families are plain has the kernel claims. -/
theorem Ordered.plain_pureKernel (sig : Ordered S)
    (plain : ∀ f F, S.families f = some F → F.Plain) (R : Runtime) : PureKernel S :=
  Interprets.pureKernel (sig.plainModel plain R)

/-- **deep canonicity for plain signatures**: a closed term of a plain member evaluates to a
canonical tree of constructors and literals, and is convertible to it. -/
theorem Ordered.plain_canonicalTree (sig : Ordered S)
    (plain : ∀ f F, S.families f = some F → F.Plain) (R : Runtime) {g j : Nat} {G : Family}
    {M : Member} (found : S.families g = some G) (member : G.members[j]? = some M) {b : Tm}
    (d : Typed S b (.data g j .nil .nil)) :
    ∃ u w, Red S .deep b u ∧ Canonical S false u w ∧ Typed S u (.data g j .nil .nil) ∧
      Equal S b u (.data g j .nil .nil) := by
  have model : Interprets S S R := sig.plainModel plain R
  obtain ⟨u, w, dy, -, cu, tu, ru⟩ :=
    sig.plainReads (Extends.refl S) model plain g G j M found member b b (Interprets.term model d)
  exact ⟨u, w, dy, cu, tu, ru.checked.equal⟩

end LambdaP.Full
