/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealPrimitive

/-!
# induction on erased typing rules
-/

namespace LambdaP.Full

/-- a global name in the prefix realises its kernel body in the final runtime. -/
def Globals (U S : Signature) (R : Runtime) : Prop :=
  ∀ {g A b}, U.definitions g = some (A, b) → ∀ env,
    Realises R env (.glob (totalName g)) (Real S R A b)

/-- the recursor operation needed by the induction. -/
def Recursors (U S : Signature) (R : Runtime) : Prop :=
  ∀ {Γ f F j M p ms hs ix s l m}, U.families f = some F → F.members[j]? = some M →
    ms.get j = some m → Judg U Γ (.fields p (bound F.params) blank) →
    Judg U Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) →
    Judg U Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) →
    Judg U Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
    Judg U Γ (.typed s (.data f j p ix)) →
    RealFields U S R Γ hs (methodTele f F) (ms.spineSub (p.spineSub blank)) →
    RealTerm U S R Γ s (.data f j p ix) →
    RealTerm U S R Γ (.elim f j p ms hs ix s) (.app true (apps m [] ix) s)

/-- the two runtime assertions used by induction. equalities already act
on realisers by the fundamental lemma. -/
def Erased (U S : Signature) (R : Runtime) (Γ : Ctx) : Form → Prop
  | .typed t A => RealTerm U S R Γ t A
  | .fields s es b => RealFields U S R Γ s es b
  | _ => True

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {P : Program} {J : Form}
  {g : Nat} {A b : Tm}

/-- a global run is read at the transparent constant by unfolding. -/
theorem Globals.name (h : Globals U S R) (ext : Extends U S) (model : Interprets S S R)
    (found : U.definitions g = some (A, b)) (check : DefinitionChecked U A b) :
    RealTerm U S R Γ (.const g) A := by
  intro σ ρ env e _ _ er _ _ _ run
  cases er
  obtain ⟨ca, cb, ⟨_, ty⟩, term⟩ := check
  rw [closed_subst ca]
  exact (h found env _ _ _ run).equal model
    (.symm (.unfold (ext.definitions found) ca cb (ty.extend ext) (term.extend ext)))

/-- realisation by induction on typing in a declaration prefix. -/
theorem Judg.erased (d : Judg U Γ J) (world : RealWorld P R) (runs : P.Runs R)
    (ext : Extends U P.sig) (names : Globals U P.sig R) (recs : Recursors U P.sig R) :
    Erased U P.sig R Γ J := by
  induction d <;> simp only [Erased] at * <;> try trivial
  case nil => exact .nil
  case cons ty _ head tail => exact .cons (ty.extend ext) head tail
  case var v => exact RealTerm.var v
  case sort | void | litTy | pi | id | data =>
    intro _ _ _ _ _ _ _ _ _ _ _
    exact Real.universe _ _ _
  case lit =>
    intro _ _ _ _ _ _ er _ _ _ run
    cases er
    cases run
    unfold Real
    rw [Tm.subst, (lit_meaning P.sig R).chosen]
    exact ⟨_, .refl .lit, rfl⟩
  case lam A B d _ _ body =>
    exact RealTerm.lam world.model (A.extend ext) (B.extend ext) (d.extend ext) body
  case app f a fn arg =>
    exact RealTerm.app world.model (f.extend ext) (a.extend ext) fn arg
  case letE A a b _ arg body =>
    exact RealTerm.letE world.model (A.extend ext) (a.extend ext) (b.extend ext) arg body
  case abort =>
    intro _ _ _ _ _ _ er _ _ _ run
    cases er
    cases run
  case refl A x _ _ =>
    intro _ _ _ _ sub _ _ _ _ _ _
    exact Real.identity (Interprets.term world.model (((Judg.refl A x).extend ext).subst sub))
  case jElim A _ _ q m d _ _ _ _ _ base =>
    exact RealTerm.jElim world.sig world.model (A.extend ext) (q.extend ext)
      (m.extend ext) (d.extend ext) base
  case prim found args _ a _ =>
    exact RealTerm.prim (world.prims runs) (ext.primitives found) args.isSpine a
  case const g ca cb A d _ _ => exact Globals.name names ext world.model g ⟨ca, cb, ⟨_, A⟩, d⟩
  case con found mem ctor params _ _ _ args _ =>
    exact RealTerm.con world.toModelWorld ext found mem ctor params args
  case elim f m g p ms hs ix s _ _ methods _ major =>
    exact recs f m g p ms hs ix s methods major
  case split =>
    intro _ _ _ _ _ _ er
    cases er
  case conv _ eq term _ =>
    intro σ ρ env e sub supply er n u v run
    exact (term sub supply er n u v run).convert world.model ((eq.extend ext).subst sub)
  case litCase labels m b d _ _ br df scr =>
    exact RealTerm.litCase world.sig world.model labels (m.extend ext)
      (fun v t e => (b v t e).extend ext) (fun v e => (d v e).extend ext) br df scr

/-- the empty layout instance supplies the closed realisation statement. -/
theorem RealWorld.closed (world : RealWorld P R)
    (names : P.Runs R → Globals P.sig P.sig R)
    (recs : P.Runs R → Recursors P.sig P.sig R) : Realisation P R := by
  intro runs A u e steps unfoldings v ty _ er ev
  have term : RealTerm P.sig P.sig R [] u A :=
    ty.erased world runs (.refl _) (names runs) (recs runs)
  exact term.closed er _ _ _ ev

end LambdaP.Full
