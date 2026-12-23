/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Laws

/-!
# partial equivalence and head expansion
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

/-- the semantic relation is symmetric and transitive. it admits typed
head expansion, and relates the same terms. -/
structure Per (Sg : Signature) (A : Tm) (S : Sem) : Prop where
  symm : ∀ {x y}, S.rel x y → S.rel y x
  trans : ∀ {x y z}, S.rel x y → S.rel y z → S.rel x z
  expand : ∀ {x y z}, Typed Sg x A → Reduces Sg x y A → S.rel y z → S.rel x z

variable {Sg : Signature} {S T : Sem} {A B : Tm}

/-- typed equality transports both terms of the relation. -/
theorem El.convert {a b i} (h : El Sg S A a b) (eq : Equal Sg A B (.sort i)) :
    El Sg S B a b :=
  ⟨.conv h.1 eq, .conv h.2.1 eq, .convEq h.2.2.1 eq, h.2.2.2⟩

/-- the laws are unchanged by conversion of the carrier. -/
theorem Per.convert {i} (h : Per Sg A S) (eq : Equal Sg A B (.sort i)) : Per Sg B S :=
  ⟨h.symm, h.trans, fun t r => h.expand (.conv t (.symm eq)) (r.convert (.symm eq))⟩

/-- symmetry including typing. -/
theorem Per.flip (h : Per Sg A S) {a b} (e : El Sg S A a b) : El Sg S A b a :=
  ⟨e.2.1, e.1, .symm e.2.2.1, h.symm e.2.2.2⟩

/-- transitivity including typing. -/
theorem Per.chain (h : Per Sg A S) {a b c} (e : El Sg S A a b) (d : El Sg S A b c) :
    El Sg S A a c :=
  ⟨e.1, d.2.1, .trans e.2.2.1 d.2.2.1, h.trans e.2.2.2 d.2.2.2⟩

/-- either endpoint is related to itself. -/
theorem Per.left (h : Per Sg A S) {a b} (e : El Sg S A a b) : El Sg S A a a :=
  h.chain e (h.flip e)

/-- head expansion including typing. -/
theorem Per.head (h : Per Sg A S) {a b c} (t : Typed Sg a A) (r : Reduces Sg a b A)
    (e : El Sg S A b c) : El Sg S A a c :=
  ⟨t, e.2.1, .trans r.2.2 e.2.2.1, h.expand t r e.2.2.2⟩

/-- universes use uniqueness at the middle type. -/
theorem universe_per (i : Nat) : Per Sg (.sort i) (universeSem Sg i) where
  symm := by
    intro X Y h
    obtain ⟨T, x, y⟩ := universe_rel.mp h
    exact universe_rel.mpr ⟨T, y, x⟩
  trans := by
    intro X Y Z h k
    obtain ⟨T, x, y⟩ := universe_rel.mp h
    obtain ⟨U, y', z⟩ := universe_rel.mp k
    cases y.unique y'
    exact universe_rel.mpr ⟨T, x, z⟩
  expand := by
    intro X Y Z t r h
    obtain ⟨T, y, z⟩ := universe_rel.mp h
    exact universe_rel.mpr ⟨T, y.expand t r, z⟩

/-- blocked terms satisfy the laws at every type. -/
theorem blocked_per {A : Tm} {head : Head} :
    Per Sg A ⟨fun a b => Blocked Sg a ∧ Blocked Sg b, head⟩ :=
  ⟨And.symm, fun h k => ⟨h.1, k.2⟩, fun _ r h => ⟨h.1.expand r.1, h.2⟩⟩

/-- deterministic reduction identifies the middle literal. -/
theorem lit_per : Per Sg .litTy (litSem Sg) where
  symm h := h.imp And.symm fun ⟨v, a, b⟩ => ⟨v, b, a⟩
  trans := by
    rintro _ _ _ (⟨x, y⟩ | ⟨v, a, b⟩) (⟨y', z⟩ | ⟨w, b', c⟩)
    · exact .inl ⟨x, z⟩
    · exact (y.no_value b'.1 trivial).elim
    · exact (y'.no_value b.1 trivial).elim
    · cases b.unique b' trivial trivial
      exact .inr ⟨v, a, c⟩
  expand := fun _ r h => h.imp (fun h => ⟨h.1.expand r.1, h.2⟩) fun ⟨v, a, b⟩ => ⟨v, r.trans a, b⟩

/-- identity proofs agree with the same reflexivity term. -/
theorem id_per {C SC x y} : Per Sg (.id C x y) (idSem Sg C SC x y) where
  symm h := h.imp And.symm fun ⟨e, p, q, a, b⟩ => ⟨e, q, p, b, a⟩
  trans := by
    rintro _ _ _ (⟨x, y⟩ | ⟨e, p, _, a, b⟩) (⟨y', z⟩ | ⟨_, _, q, ⟨_, _, b'⟩, c⟩)
    · exact .inl ⟨x, z⟩
    · exact (y.no_value b'.1 trivial).elim
    · obtain ⟨_, _, b⟩ := b
      exact (y'.no_value b.1 trivial).elim
    · exact .inr ⟨e, p, q, a, c⟩
  expand := fun _ r h => h.imp (fun h => ⟨h.1.expand r.1, h.2⟩) fun ⟨e, p, q, ⟨T, t, a⟩, b⟩ =>
    ⟨e, .trans r.2.2 p, q, ⟨T, t, r.trans a⟩, b⟩

/-- the product laws use the same codomain at related inputs. -/
theorem pi_per {k B C SB} {F : Tm → Sem} {n}
    (dom : Per Sg B SB)
    (cod : ∀ a b, El Sg SB B a b → Per Sg (C.inst a) (F a))
    (same : ∀ a b, El Sg SB B a b → F a = F b)
    (eq : ∀ a b, El Sg SB B a b → Equal Sg (C.inst a) (C.inst b) (.sort n)) :
    Per Sg (.pi k B C) (piSem Sg k B C SB F) where
  symm := by
    intro f g h a b e
    have r := (cod b a (dom.flip e)).flip (h b a (dom.flip e))
    rw [← same a b e] at r
    exact r.convert (.symm (eq a b e))
  trans := by
    intro f g h fg gh a b e
    exact (cod a b e).chain (fg a a (dom.left e)) (gh a b e)
  expand := by
    intro f g h t r gh a b e
    exact (cod a b e).head (.app t e.1)
      ⟨r.1.app k a, .app r.2.1 e.1, .appCong r.2.2 (.reflexive e.1)⟩ (gh a b e)

end LambdaP.Full.Open
