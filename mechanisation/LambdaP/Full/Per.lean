/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Laws

/-!
# partial equivalence and head expansion
-/

namespace LambdaP.Full

/-- the semantic relation is symmetric and transitive. it admits typed
head expansion, and related terms have the same realisers. -/
structure Per (Sg : Signature) (A : Tm) (S : Sem) : Prop where
  symm : ∀ {x y}, S.rel x y → S.rel y x
  trans : ∀ {x y z}, S.rel x y → S.rel y z → S.rel x z
  expand : ∀ {x y z}, Typed Sg x A → Reduces Sg x y A → S.rel y z → S.rel x z
  real : ∀ {x y v}, S.rel x y → S.real x v → S.real y v

variable {Sg : Signature} {run : Runtime} {S T : Sem} {A B : Tm}

/-- typed equality transports both terms of the relation. -/
theorem El.convert {a b i} (h : El Sg S A a b) (eq : Equal Sg A B (.sort i)) :
    El Sg S B a b :=
  ⟨.conv h.1 eq, .conv h.2.1 eq, .convEq h.2.2.1 eq, h.2.2.2⟩

/-- typed reduction transports across conversion. -/
theorem Reduces.convert {a b i} (h : Reduces Sg a b A) (eq : Equal Sg A B (.sort i)) :
    Reduces Sg a b B :=
  ⟨h.1, .conv h.2.1 eq, .convEq h.2.2 eq⟩

/-- the laws are unchanged by conversion of the carrier. -/
theorem Per.convert {i} (h : Per Sg A S) (eq : Equal Sg A B (.sort i)) : Per Sg B S :=
  ⟨h.symm, h.trans, fun t r => h.expand (.conv t (.symm eq)) (r.convert (.symm eq)), h.real⟩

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

/-- changing representatives does not change the set of realisers. -/
theorem Per.realisers (h : Per Sg A S) {a b v} (e : El Sg S A a b) :
    S.real a v ↔ S.real b v := ⟨h.real e.2.2.2, h.real (h.symm e.2.2.2)⟩

/-- universes use uniqueness at the middle type. -/
theorem universe_per (i : Nat) : Per Sg (.sort i) (universeSem Sg run i) where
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
    intro X Y Z _ r h
    obtain ⟨T, y, z⟩ := universe_rel.mp h
    exact universe_rel.mpr ⟨T, y.expand r, z⟩
  real := fun _ _ => by rw [universeSem]; trivial

/-- nothing is related at the empty type. -/
theorem void_per : Per Sg .void voidSem :=
  ⟨False.elim, fun h => False.elim h, fun _ _ h => False.elim h, fun h => False.elim h⟩

/-- deterministic reduction identifies the middle literal. -/
theorem lit_per : Per Sg .litTy (litSem Sg) where
  symm := fun ⟨v, a, b⟩ => ⟨v, b, a⟩
  trans := by
    rintro _ _ _ ⟨v, a, b⟩ ⟨w, b', c⟩
    cases b.unique b' trivial trivial
    exact ⟨v, a, c⟩
  expand := fun _ r ⟨v, a, b⟩ => ⟨v, r.trans a, b⟩
  real := by
    rintro _ _ _ ⟨n, a, b⟩ ⟨m, r, e⟩
    cases a.unique r trivial trivial
    exact ⟨n, b, e⟩

/-- identity proofs agree with the same reflexivity term. -/
theorem id_per {C SC x y} : Per Sg (.id C x y) (idSem Sg C SC x y) where
  symm := fun ⟨e, p, q, a, b⟩ => ⟨e, q, p, b, a⟩
  trans := fun ⟨e, p, _, a, _⟩ ⟨_, _, q, _, b⟩ => ⟨e, p, q, a, b⟩
  expand := fun _ r ⟨e, p, q, ⟨T, t, a⟩, b⟩ =>
    ⟨e, .trans r.2.2 p, q, ⟨T, t, r.trans a⟩, b⟩
  real := fun _ _ => trivial

/-- head reduction lifts through the function position. -/
theorem Steps.app {f g} (r : Steps Sg f g) (k : Bool) (a : Tm) :
    Steps Sg (.app k f a) (.app k g a) := by
  induction r with
  | refl => exact .refl _
  | step step _ ih => exact .step (.appFun step) ih

/-- the product laws use the same codomain at related inputs. -/
theorem pi_per {k B C SB} {F : Tm → Sem} {n}
    (dom : Per Sg B SB)
    (cod : ∀ a b, El Sg SB B a b → Per Sg (C.inst a) (F a))
    (same : ∀ a b, El Sg SB B a b → F a = F b)
    (eq : ∀ a b, El Sg SB B a b → Equal Sg (C.inst a) (C.inst b) (.sort n)) :
    Per Sg (.pi k B C) (piSem Sg run k B C SB F) where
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
  real := by
    intro f g v fg w
    cases k with
    | false => exact fun a e => (cod a a e).real (fg a a e).2.2.2 (w a e)
    | true =>
        obtain ⟨env, body, hv, runs⟩ := w
        exact ⟨env, body, hv, fun a u e real s i val ev =>
          (cod a a e).real (fg a a e).2.2.2 (runs a u e real s i val ev)⟩

end LambdaP.Full
