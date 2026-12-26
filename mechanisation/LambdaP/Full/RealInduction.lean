/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealCalls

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

/-- the source case needed by the induction. its methods are read as clauses. -/
def Splits (U S : Signature) (R : Runtime) : Prop :=
  ∀ {Γ f F j M p ms hs ix s l m}, U.families f = some F → F.members[j]? = some M →
    ms.get j = some m → Judg U Γ (.fields p (bound F.params) blank) →
    Judg U Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) →
    Judg U Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) →
    Judg U Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
    Judg U Γ (.typed s (.data f j p ix)) →
    ClauseFields U S R Γ hs (methodTele f F) (ms.spineSub (p.spineSub blank)) →
    RealTerm U S R Γ s (.data f j p ix) →
    RealTerm U S R Γ (.split f j p ms hs ix s) (.app true (apps m [] ix) s)

/-- the runtime assertions used by induction, for the code of a term and for its clauses.
equalities already act on realisers by the fundamental lemma. -/
def Erased (U S : Signature) (R : Runtime) (Γ : Ctx) : Form → Prop
  | .typed t A => RealTerm U S R Γ t A ∧ RealClause U S R Γ t A
  | .fields s es b => RealFields U S R Γ s es b ∧ ClauseFields U S R Γ s es b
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

/-- a former other than an abstraction realises its clause when it realises its code. -/
theorem RealTerm.both {t : Tm} (model : Interprets S S R) (h : RealTerm U S R Γ t A)
    (other : ∀ k D b, t ≠ .lam k D b) : RealTerm U S R Γ t A ∧ RealClause U S R Γ t A :=
  ⟨h, h.clause model other⟩

/-- realisation by induction on typing in a declaration prefix. -/
theorem Judg.erased (d : Judg U Γ J) (world : RealWorld P R) (runs : P.Runs R)
    (ext : Extends U P.sig) (names : Globals U P.sig R) (recs : Recursors U P.sig R)
    (splits : Splits U P.sig R) : Erased U P.sig R Γ J := by
  induction d <;> simp only [Erased] at * <;> try trivial
  case nil => exact ⟨.nil, .nil⟩
  case cons ty _ head tail =>
    exact ⟨.cons (ty.extend ext) head.1 tail.1, .cons head.2 tail.2⟩
  case lam k _ _ _ _ _ A B d _ _ body =>
    have whole : RealTerm U P.sig R _ (.lam k _ _) (.pi k _ _) :=
      RealTerm.lam world.model (A.extend ext) (B.extend ext) (d.extend ext) body.1
    exact ⟨whole, RealClause.lam world.sig world.model (A.extend ext) (B.extend ext) (d.extend ext) whole
      body.2⟩
  case conv _ eq term _ =>
    refine ⟨?_, RealClause.conv (eq.extend ext) term.2⟩
    intro σ ρ env e sub supply er n u v run
    exact (term.1 sub supply er n u v run).convert world.model ((eq.extend ext).subst sub)
  all_goals refine RealTerm.both world.model ?_ (by intro _ _ _ e; cases e)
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
  case app f a fn arg =>
    exact RealTerm.app world.model (f.extend ext) (a.extend ext) fn.1 arg.1
  case letE A a b _ arg body =>
    exact RealTerm.letE world.model (A.extend ext) (a.extend ext) (b.extend ext) arg.1 body.1
  case abort =>
    intro _ _ _ _ _ _ er _ _ _ run
    cases er
    cases run
  case refl A x _ _ =>
    intro _ _ _ _ sub _ _ _ _ _ _
    exact Real.identity (Interprets.term world.model (((Judg.refl A x).extend ext).subst sub))
  case jElim A _ _ q m d _ _ _ _ _ base =>
    exact RealTerm.jElim world.sig world.model (A.extend ext) (q.extend ext)
      (m.extend ext) (d.extend ext) base.1
  case prim found args _ a _ =>
    exact RealTerm.prim (world.prims runs) (ext.primitives found) args.isSpine a.1
  case const g ca cb A d _ _ => exact Globals.name names ext world.model g ⟨ca, cb, ⟨_, A⟩, d⟩
  case con found mem ctor params _ _ _ args _ =>
    exact RealTerm.con world.toModelWorld ext found mem ctor params args.1
  case elim f m g p ms hs ix s _ _ methods _ major =>
    exact recs f m g p ms hs ix s methods.1 major.1
  case split f m g p ms hs ix s _ _ methods _ major =>
    exact splits f m g p ms hs ix s methods.2 major.1
  case call op fits app ih =>
    exact RealTerm.call world.model runs world.calls (ext.operations op) fits
      ((Judg.callApps op fits app).extend ext) ih.1
  case litCase labels m b d _ _ br df scr =>
    exact RealTerm.litCase world.sig world.model labels (m.extend ext)
      (fun v t e => (b v t e).extend ext) (fun v e => (d v e).extend ext)
      (fun v t e => (br v t e).1) (fun v e => (df v e).1) scr.1

/-- the empty layout instance supplies the closed realisation statement. -/
theorem RealWorld.closed (world : RealWorld P R)
    (names : P.Runs R → Globals P.sig P.sig R)
    (recs : P.Runs R → Recursors P.sig P.sig R)
    (splits : P.Runs R → Splits P.sig P.sig R) : Realisation P R := by
  intro runs A u e steps unfoldings v ty _ er ev
  have term : RealTerm P.sig P.sig R [] u A :=
    (ty.erased world runs (.refl _) (names runs) (recs runs) (splits runs)).1
  exact term.closed er _ _ _ ev

end LambdaP.Full
