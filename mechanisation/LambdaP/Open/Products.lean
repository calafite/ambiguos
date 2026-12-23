/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Instances

/-!
# interpretation of dependent products
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {A A' B B' f g x y z : Tm}
  {k : Bool} {i j : Nat} {T : Sem}

/-- changing both parts of a product preserves its interpretation. -/
theorem piSem.convert {F : Tm → Sem} (dom : Equal S A A' (.sort i))
    (cod : ∀ a b, El S T A a b → Equal S (B.inst a) (B'.inst a) (.sort j)) :
    piSem S k A B T F = piSem S k A' B' T F := by
  have domain : TypePath S A = TypePath S A' :=
    funext fun X => propext ⟨.step (.symm dom), .step dom⟩
  have fibre : (fun a D => El S T A a a ∧ TypePath S (B.inst a) D) =
      fun a D => El S T A' a a ∧ TypePath S (B'.inst a) D := by
    funext a D
    exact propext ⟨fun ⟨e, p⟩ => ⟨e.convert dom, .step (.symm (cod a a e)) p⟩,
      fun ⟨e, p⟩ => ⟨e.convert (.symm dom), .step (cod a a (e.convert (.symm dom))) p⟩⟩
  unfold piSem
  rw [domain, fibre]
  simp only [Sem.mk.injEq, and_true]
  funext f g
  apply propext
  constructor
  · intro h a b e
    exact (h a b (e.convert (.symm dom))).convert (cod a b (e.convert (.symm dom)))
  · intro h a b e
    exact (h a b (e.convert dom)).convert (.symm (cod a b e))

/-- decode both endpoints using the meaning chosen at the first one. -/
theorem Related.meanings (h : Related S (.sort i) A B) :
    Meaning S i A (meaningOf S A) ∧ Meaning S i B (meaningOf S A) := by
  obtain ⟨_, m, n⟩ := h.decode
  rw [m.chosen]
  exact ⟨m, n⟩

/-- interpret a product using any choice agreeing with all reached codomains. -/
theorem product_meaning {F : Tm → Sem}
    (ty : Typed S (.pi k A B) (.sort (max i j))) (m : Meaning S i A T)
    (cod : ∀ a b, El S T A a b → Related S (.sort j) (B.inst a) (B.inst b))
    (choice : ∀ a b, El S T A a b → Meaning S j (B.inst a) (F a)) :
    Meaning S (max i j) (.pi k A B) (piSem S k A B T F) := by
  refine .pi (.refl ty) m choice ?_ (fun a b h => (cod a b h).checked.equal)
  intro a b h
  obtain ⟨_, l, r⟩ := (cod a b h).decode
  rwa [← l.unique (choice a b h)]

/-- formation and congruence for closed products. -/
theorem Related.pi (pair : CheckedPair S (.sort (max i j)) (.pi k A B) (.pi k A' B'))
    (dom : Related S (.sort i) A A')
    (cod : ∀ a b, Related S A a b → Related S (.sort j) (B.inst a) (B'.inst b)) :
    Related S (.sort (max i j)) (.pi k A B) (.pi k A' B') := by
  obtain ⟨T, m, n⟩ := dom.decode
  let F := fun a => meaningOf S (B.inst a)
  have test : ∀ a b, El S T A a b → Related S (.sort j) (B.inst a) (B'.inst b) :=
    fun a b h => cod a b ⟨_, _, m, h⟩
  have l := product_meaning (j := j) (F := F) pair.left m
    (fun a b h => (test a b h).trans (test b b (m.per.left (m.per.flip h))).symm)
    (fun a b h => (test a b h).meanings.1)
  refine pair.types l ?_
  rw [piSem.convert (A' := A') (B' := B') (j := j) dom.checked.equal
    (fun a _ h => (test a a (m.per.left h)).checked.equal)]
  refine product_meaning (j := j) pair.right n ?_ ?_
  · intro a b h
    have e := h.convert (.symm dom.checked.equal)
    exact (test a a (m.per.left e)).symm.trans (test a b e)
  · intro a b h
    exact (test a a (m.per.left (h.convert (.symm dom.checked.equal)))).meanings.2

/-- application at a common base argument. -/
theorem Related.app (fn : Related S (.pi k A B) f g)
    (a : Related S A x y) (b : Related S A x z) :
    Related S (B.inst x) (.app k f y) (.app k g z) := by
  obtain ⟨_, _, h, _, _, _, test⟩ := fn
  cases h with
  | pi r m l right eq =>
      cases r.fixed trivial
      have d := a.atMeaning m
      have e := (a.symm.trans b).atMeaning m
      have result := test _ _ e
      rw [← (right _ _ d).unique (l _ _ e)] at result
      exact ⟨_, _, l _ _ d, result.convert (.symm (eq _ _ d))⟩
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial
  | neutral _ b => exact (b.no_value (.refl _) trivial).elim

/-- the interpretation of a product records its domain and its fibres. -/
theorem Meaning.pi_head {k : Bool} {B C : Tm} (h : Meaning S i (.pi k B C) T) :
    T.head = .pi k (TypePath S B)
      fun a D => El S (meaningOf S B) B a a ∧ TypePath S (C.inst a) D := by
  cases h with
  | pi r dom => cases r.fixed trivial; rw [dom.chosen]; rfl
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial
  | neutral _ b => exact (b.no_value (.refl _) trivial).elim

variable {Γ : Ctx}

/-- congruence of open products uses the extended environments pointwise. -/
theorem Linked.pi (sig : CheckedTables S) (ty : IsType S Γ A)
    (eq : Judg S Γ (.equal (.pi k A B) (.pi k A' B') (.sort (max i j))))
    (dom : Linked S Γ (.sort i) A A') (cod : Linked S (A :: Γ) (.sort j) B B') :
    Linked S Γ (.sort (max i j)) (.pi k A B) (.pi k A' B') := by
  intro ρ σ τ l r
  apply Related.pi (eq.closings sig l r) (dom l r)
  intro a b h
  have d := l.symm.trans r
  rw [Tm.subst_up_inst, Tm.subst_up_inst]
  exact cod (d.left.push ty (dom.left d.left d.left) h.left)
    (d.push ty (dom.left d.left d) h)

/-- interpretation of both marks of application. -/
theorem Linked.app (fn : Linked S Γ (.pi k A B) f g) (a : Linked S Γ A x y) :
    Linked S Γ (B.inst x) (.app k f x) (.app k g y) := by
  intro ρ σ τ l r
  rw [Tm.subst_inst]
  exact (fn l r).app (a.left l.left l) (a l.left r)

end LambdaP.Full.Open
