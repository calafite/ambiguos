/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Binders

/-!
# interpretation of identity and reflexivity
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {Γ : Ctx} {T : Sem}
  {A A' x y x' y' q q' : Tm} {i j : Nat}

/-- changing endpoints and the carrier transports all proof witnesses. -/
theorem idSem.move (ty : CheckedPair S (.sort i) A A') (a : El S T A x x')
    (b : El S T A y y') (laws : Per S A T)
    (h : (idSem S A T x y).rel q q') : (idSem S A' T x' y').rel q q' := by
  obtain ⟨e, d, d', ⟨C, t, r⟩, D, u, s⟩ := h
  have eq := Judg.idCong ty.equal a.2.2.1 b.2.2.1
  have refl : Equal S (.refl A x) (.refl A' x') (.id A x y) :=
    .convEq (.reflCong ty.equal a.2.2.1)
      (.idCong (.reflexive ty.left) (.reflexive a.1) e.2.2.1)
  exact ⟨(laws.chain (laws.flip a) (laws.chain e b)).convert ty.equal,
    .convEq (.trans d refl) eq, .convEq (.trans d' refl) eq,
    ⟨C, t, r.convert eq⟩, ⟨D, u, s.convert eq⟩⟩

/-- identity interpretations are equal at related carriers and endpoints. -/
theorem idSem.convert (ty : CheckedPair S (.sort i) A A') (a : El S T A x x')
    (b : El S T A y y') (laws : Per S A T) :
    idSem S A T x y = idSem S A' T x' y' := by
  have back : CheckedPair S (.sort i) A' A := ⟨ty.right, ty.left, .symm ty.equal⟩
  have rel : (idSem S A T x y).rel = (idSem S A' T x' y').rel := by
    funext u v
    exact propext ⟨idSem.move ty a b laws,
      idSem.move back ((laws.flip a).convert ty.equal) ((laws.flip b).convert ty.equal)
        (laws.convert ty.equal)⟩
  exact congrArg (fun r => Sem.mk r (fun _ _ => True) .id none .leaf) rel

/-- interpretation of the identity type former. -/
theorem Related.identity (pair : CheckedPair S (.sort i) (.id A x y) (.id A' x' y'))
    (ty : Related S R (.sort i) A A') (a : Related S R A x x') (b : Related S R A y y') :
    Related S R (.sort i) (.id A x y) (.id A' x' y') := by
  obtain ⟨_, l, r⟩ := ty.decode
  have left := Interp.id (Reduces.refl pair.left) l (a.left.atMeaning l) (b.left.atMeaning l)
  refine pair.types left ?_
  rw [idSem.convert ty.checked (a.atMeaning l) (b.atMeaning l) l.per]
  exact .id (.refl pair.right) r ((a.right.convert ty).atMeaning r) ((b.right.convert ty).atMeaning r)

/-- identity formation and congruence under any closing substitution. -/
theorem Linked.identity (sig : Ordered S)
    (eq : Judg S Γ (.equal (.id A x y) (.id A' x' y') (.sort i)))
    (ty : Linked S R Γ (.sort i) A A') (a : Linked S R Γ A x x')
    (b : Linked S R Γ A y y') :
    Linked S R Γ (.sort i) (.id A x y) (.id A' x' y') := by
  intro ρ σ τ l r
  exact Related.identity (eq.instances sig l r) (ty l r)
    ((a l r).convert (ty.left l.left l)) ((b l r).convert (ty.left l.left l))

/-- reflexivity at the base gives both comparisons by functionality. -/
theorem Linked.refl (sig : Ordered S) (ty : Linked S R Γ (.sort i) A A)
    (a : Linked S R Γ A x x)
    (eq : Judg S Γ (.equal (.refl A x) (.refl A' x') (.id A x x))) :
    Linked S R Γ (.id A x x) (.refl A x) (.refl A' x') := by
  intro ρ σ τ l r
  have m := (ty l.left l.left).meanings.1
  have e := (a l.left l.left).atMeaning m
  have dt := (ty l.left l.left).checked.left
  have pair := eq.instances sig l r
  have base := (eq.instances sig l.left r).equal
  refine pair.related (.id (.refl (.id dt e.1 e.1)) m e e) ?_
  exact ⟨e, .trans pair.equal (.symm base), .symm base, ⟨_, _, .refl pair.left⟩,
    ⟨_, _, .refl pair.right⟩⟩

/-- identity witnesses relate the endpoints and validate the reflexivity case. -/
theorem Related.proof (sig : Ordered S) (h : Related S R (.id A x y) q q') :
    Related S R A x y ∧ Related S R (.id A x y) q (.refl A x) ∧
    (∃ B t, Steps S q (.refl B t)) ∧ (∃ B t, Steps S q' (.refl B t)) := by
  obtain ⟨_, _, m, _, _, _, test⟩ := h
  cases m with
  | id r carrier a b =>
    cases r.fixed trivial
    obtain ⟨e, eq, _, ⟨C, t, u⟩, D, v, w⟩ := test
    have pair := CheckedPair.ofEq sig eq
    exact ⟨⟨_, _, carrier, e⟩, pair.related (.id r carrier a b)
      ⟨e, eq, .reflexive pair.right, ⟨_, _, u⟩, ⟨_, _, .refl pair.right⟩⟩,
      ⟨_, _, u.1⟩, ⟨_, _, w.1⟩⟩
  | sort r | void r | litTy r | pi r | data r => cases r.fixed trivial

end LambdaP.Full
