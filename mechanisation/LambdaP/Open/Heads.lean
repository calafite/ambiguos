/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Open.Fundamental

/-!
# the contractions are typed equalities in every context

convertible types have one semantic type, which records the head of the type and the classes of its
parts. so convertible products have convertible parts, and a redex which is typed at any type is
equal to its contractum there.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {U : Signature} {S : Place} {Γ : Ctx} {A B C D T : Tm} {i : Nat} {k : Bool}

/-- a typed spine is related to itself over its own context. -/
theorem _root_.LambdaP.Full.Judg.openFields {s : Tm} {es : List Entry} {b : Sub}
    (d : Judg U Γ (.fields s es b)) (sig : Ordered U) (wf : Formed U Γ) :
    SpineAt ⟨U, Γ⟩ es b s s s := by
  have h : LinkedFields ⟨U, Γ⟩ Γ es b s s := sig.openInterprets wf d
  have out := h (.identity sig wf) (.identity sig wf)
  simpa only [Tm.subst_var] using out

/-- every link of a conversion chain keeps the semantic type. -/
theorem TypePath.same (h : TypePath ⟨U, Γ⟩ A B) (sig : Ordered U) (wf : Formed U Γ) :
    meaningOf ⟨U, Γ⟩ A = meaningOf ⟨U, Γ⟩ B := by
  induction h with
  | refl => rfl
  | step e _ ih => exact ((Judg.openEqual e sig wf).meanings.2.chosen.symm).trans ih

/-- compose chains of type conversions. -/
theorem TypePath.trans (h : TypePath S A B) (g : TypePath S B C) : TypePath S A C := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

/-- reverse a sequence of type conversions. -/
theorem TypePath.symm (h : TypePath S A B) : TypePath S B A := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact ih.trans (.step (.symm e) .refl)

/-- transfer typing along a sequence of conversions. -/
theorem TypePath.term {x : Tm} (h : TypePath S A B) (t : Typed S x A) : Typed S x B := by
  induction h with
  | refl => exact t
  | step e _ ih => exact ih (.conv t e)

/-- transfer equality along a sequence of conversions. -/
theorem TypePath.equal {x y : Tm} (h : TypePath S A B) (t : Equal S x y A) : Equal S x y B := by
  induction h with
  | refl => exact t
  | step e _ ih => exact ih (.convEq t e)

/-- an abstraction is typed by its own parts, up to conversion of its type. -/
theorem _root_.LambdaP.Full.Judg.lamParts {b : Tm} (d : Judg U Γ (.typed (.lam k A b) T)) :
    ∃ i j B, Judg U Γ (.typed A (.sort i)) ∧ Judg U (A :: Γ) (.typed B (.sort j)) ∧
      Judg U (A :: Γ) (.typed b B) ∧ TypePath ⟨U, Γ⟩ (.pi k A B) T := by
  generalize shape : Form.typed (.lam k A b) T = J at d
  induction d generalizing T <;> cases shape
  case lam ty cod _ _ body _ => exact ⟨_, _, _, ty, cod, body, .refl⟩
  case conv e _ _ ih =>
    obtain ⟨i, j, B, ty, cod, body, path⟩ := ih rfl
    exact ⟨i, j, B, ty, cod, body, path.trans (.step e .refl)⟩

/-- **convertible products have convertible domains, and convertible fibres** at each argument. -/
theorem TypePath.products {x y : Tm} (h : TypePath ⟨U, Γ⟩ (.pi k A B) (.pi k C D))
    (sig : Ordered U) (wf : Formed U Γ) (fn : Judg U Γ (.typed x (.pi k A B)))
    (a : Judg U Γ (.typed y C)) :
    TypePath ⟨U, Γ⟩ A C ∧ TypePath ⟨U, Γ⟩ (B.inst y) (D.inst y) := by
  obtain ⟨_, _, one, _⟩ := fn.openTerm sig wf
  obtain ⟨_, _, two, _⟩ := (h.term (S := ⟨U, Γ⟩) fn).openTerm sig wf
  have same := h.same sig wf
  rw [one.chosen, two.chosen] at same
  have heads := one.pi_head
  rw [same, two.pi_head] at heads
  injection heads with _ dom fib
  have path : TypePath ⟨U, Γ⟩ C A := (congrFun dom A).mpr .refl
  have fibre := congrFun (congrFun fib y) (D.inst y)
  have here : El ⟨U, Γ⟩ (meaningOf ⟨U, Γ⟩ C) C y y := (a.openTerm sig wf).chosen
  exact ⟨path.symm, (Eq.mp fibre ⟨here, .refl⟩).2⟩

/-- **beta at any type**: a typed redex is equal to its contractum. -/
theorem _root_.LambdaP.Full.Judg.betaStep {b a : Tm} (sig : Ordered U) (wf : Formed U Γ)
    (d : Judg U Γ (.typed (.app k (.lam k A b) a) T)) :
    Judg U Γ (.equal (.app k (.lam k A b) a) (b.inst a) T) := by
  generalize shape : Form.typed (.app k (.lam k A b) a) T = J at d
  induction d generalizing T <;> cases shape
  case app fn _ arg _ =>
    obtain ⟨_, _, _, ty, cod, body, path⟩ := fn.lamParts
    obtain ⟨dom, fib⟩ := path.products sig wf (.lam ty cod body) arg
    exact TypePath.equal (S := ⟨U, _⟩) fib (.beta ty cod body (dom.symm.term arg))
  case conv e _ _ ih => exact .convEq (ih wf rfl) e

/-- local definition at any type. -/
theorem _root_.LambdaP.Full.Judg.zetaStep {b a : Tm} (d : Judg U Γ (.typed (.letE k A a b) T)) :
    Judg U Γ (.equal (.letE k A a b) (b.inst a) T) := by
  generalize shape : Form.typed (.letE k A a b) T = J at d
  induction d generalizing T <;> cases shape
  case letE ty _ arg _ body _ => exact .zeta ty arg body
  case conv e _ _ ih => exact .convEq (ih rfl) e

/-- **identity elimination at reflexivity**, at any type. -/
theorem _root_.LambdaP.Full.Judg.jStep {x P d y E t : Tm} (sig : Ordered U) (wf : Formed U Γ)
    (der : Judg U Γ (.typed (.jElim A x P d y (.refl E t)) T)) :
    Judg U Γ (.equal (.jElim A x P d y (.refl E t)) d T) := by
  generalize shape : Form.typed (.jElim A x P d y (.refl E t)) T = J at der
  induction der generalizing T <;> cases shape
  case jElim ty _ _ _ motive _ base _ _ _ proof _ =>
    have ground := Ground.of sig wf
    rcases (proof.openTerm sig wf).proof ground with ⟨stop, _⟩ | ⟨a, p, _, _⟩
    · exact (stop.no_value (.refl _) trivial).elim
    · exact Related.jEquation ground ty (motive.openTerm sig wf) a p base
  case conv e _ _ ih => exact .convEq (ih wf rfl) e

/-- the selected branch of a literal case, at any type. -/
theorem _root_.LambdaP.Full.Judg.branchStep {P bs d b : Tm} {v : Nat} (table : bs.IsBranches)
    (found : bs.find v = some b) (der : Judg U Γ (.typed (.litCase P bs d (.lit v)) T)) :
    Judg U Γ (.equal (.litCase P bs d (.lit v)) b T) := by
  have whole := der
  generalize shape : Form.typed (.litCase P bs d (.lit v)) T = J at der
  induction der generalizing T <;> cases shape
  case litCase body _ _ _ _ _ => exact .litCaseBranch table whole found (body _ _ found)
  case conv e _ typed ih => exact .convEq (ih typed rfl) e

/-- the default of a literal case, at any type. -/
theorem _root_.LambdaP.Full.Judg.defaultStep {P bs d : Tm} {v : Nat} (table : bs.IsBranches)
    (found : bs.find v = none) (der : Judg U Γ (.typed (.litCase P bs d (.lit v)) T)) :
    Judg U Γ (.equal (.litCase P bs d (.lit v)) d T) := by
  have whole := der
  generalize shape : Form.typed (.litCase P bs d (.lit v)) T = J at der
  induction der generalizing T <;> cases shape
  case litCase _ _ fallback _ _ _ => exact .litCaseFallback table whole found (fallback _ found)
  case conv e _ typed ih => exact .convEq (ih typed rfl) e

/-- an entry typed in a prefix is typed in the signature. -/
theorem TypedTable.extend {p : Primitive} {V : Signature} (h : TypedTable V p)
    (ext : Extends V U) : TypedTable U p where
  args b t a e := (h.args b t a e).imp fun _ d => d.extend ext
  result := h.result.imp fun _ d => d.extend ext
  entries k o e := by
    obtain ⟨a, x, y, z, u, v⟩ := h.entries k o e
    exact ⟨a, x, y, z, u.extend ext, v.extend ext⟩

/-- every table of an ordered signature is typed in it. -/
theorem _root_.LambdaP.Full.Ordered.table {o : Nat} {p : Primitive} (h : Ordered U)
    (found : U.primitives o = some p) : TypedTable U p := by
  induction h with
  | empty => cases found
  | family _ fresh _ ih => exact (ih found).extend (.family _ fresh)
  | define _ fresh _ ih => exact (ih found).extend (.define _ _ fresh)
  | higher _ fresh _ _ ih => exact (ih found).extend (.higher _ fresh)
  | operation _ fresh check ih =>
    change insertAt _ _ _ _ = _ at found
    unfold insertAt at found
    split at found
    · cases found; exact (TypedTable.of check).extend (.operation _ fresh)
    · exact (ih found).extend (.operation _ fresh)

/-- **a table call at canonical arguments**, at any type. -/
theorem _root_.LambdaP.Full.Judg.tableStep {o : Nat} {p : Primitive} {a out : Tm} (sig : Ordered U)
    (wf : Formed U Γ) (found : U.primitives o = some p) (entry : p.lookup a = some out)
    (d : Judg U Γ (.typed (.prim o a) T)) : Judg U Γ (.equal (.prim o a) out T) := by
  generalize shape : Form.typed (.prim o a) T = J at d
  induction d generalizing T <;> cases shape
  case prim _ _ here args _ =>
    rw [found] at here; cases here
    have ground := Ground.of sig wf
    obtain ⟨key, k, _⟩ := Option.bind_eq_some_iff.1 entry
    exact ((sig.table found).entry sig.checked ground (.refl U) (sig.openInterprets wf)
      (sig.openOperations ground (.refl U)).2 found (args.openFields sig wf)
      (Tm.deep_of_key k) entry).2.1
  case conv e _ _ ih => exact .convEq (ih wf rfl) e

/-- a definition, at any type. -/
theorem _root_.LambdaP.Full.Judg.unfoldStep {g : Nat} {body : Tm}
    (found : U.definitions g = some (A, body)) (d : Judg U Γ (.typed (.const g) T)) :
    Judg U Γ (.equal (.const g) body T) := by
  generalize shape : Form.typed (.const g) T = J at d
  induction d generalizing T <;> cases shape
  case const ca cb ty term _ _ here =>
    rw [found] at here; cases here
    exact .unfold found ca cb ty term
  case conv e _ _ ih => exact .convEq (ih rfl) e

/-- **an eliminator at a constructor**, at any type. the parameters of the constructor may have
another spelling. -/
theorem _root_.LambdaP.Full.Judg.iotaStep {f j c : Nat} {F : Family} {M : Member} {K : Ctor}
    {p ms hs ix q a m : Tm} (sig : Ordered U) (wf : Formed U Γ) (found : U.families f = some F)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some K)
    (get : hs.get (F.methodIndex j c) = some m)
    (d : Judg U Γ (.typed (.elim f j p ms hs ix (.con f j c q a)) T)) :
    Judg U Γ (.equal (.elim f j p ms hs ix (.con f j c q a)) (elimReduct f F K p ms hs a m) T) := by
  have whole := d
  generalize shape : Form.typed (.elim f j p ms hs ix (.con f j c q a)) T = J at d
  induction d generalizing T <;> cases shape
  case elim here mem' dp _ slot dms _ dhs _ dix _ ds _ =>
    rw [found] at here; cases here
    rw [mem] at mem'; cases mem'
    have ground := Ground.of sig wf
    obtain ⟨pres⟩ := (sig.openOperations ground (.refl U)).2 found
    have cases_ := CasesAt.mk (dp.openFields sig wf) (dms.openFields sig wf) (dhs.openFields sig wf)
    have inds := dix.openFields sig wf
    have meaning := pres.meaning mem cases_.params inds
    have node := ((ds.openTerm sig wf).atMeaning meaning).2.2.2
    cases node with
    | blocked stop _ => exact (stop.no_value (.refl _) trivial).elim
    | value mem' ctor' ep _ red _ fields one _ =>
      rw [mem] at mem'; cases mem'
      cases red.fixed trivial
      rw [ctor] at ctor'; cases ctor'
      obtain ⟨w, _, slot', _, args, reduct⟩ := pres.reducts ground cases_ mem ctor fields
        (pres.claim ground cases_ fields)
      rw [get] at slot'; cases slot'
      have index := pres.spine cases_.params mem one
      have standard := pres.standard ground mem ctor cases_.params args ep red index
      have body := (reduct.convert (cases_.result mem index standard)).checked.left
      unfold resultAt at body
      rw [slot] at body
      exact .iota found mem ctor get dp.isSpine args.first.1.isSpine whole body
  case conv e _ typed ih => exact .convEq (ih wf typed rfl) e

end LambdaP.Full.Open
