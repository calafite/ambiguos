/-
author: Walter Linhares
created: 2026-12-24
modified: 2026-12-24
-/

import LambdaP.Full.Calls
import LambdaP.Stages.Substitute

/-!
# the rules for higher-order primitives in the source calculus

the arguments of a call may mention partial constants and run proofs. the rules of the paper hold
for them too: a call on arguments along the telescope has the result type at the arguments, equal
arguments give equal calls, and a call is equal to the term of the primitive at the arguments. the
primitive belongs to the base, so its telescope and its term are pure, and only the arguments are
source terms.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

variable {K : Calculus} {B : Base} {r : Stages} {Γ Δ : Ctx} {σ : Sub} {q : Abbreviation} {g : Nat}
  {a a' s s' t t' b e : Tm} {ds : List (Bool × Tm)}

/-- a source tuple along the telescope is a full tuple. -/
theorem Judge.full (d : Judge K B r Γ (.fields a (bound (ds.map Prod.snd)) σ)) :
    a.Fits (ds.map Prod.fst) := by
  induction ds generalizing a σ with
  | nil => cases d; trivial
  | cons _ ds ih => cases d with | cons _ rest => exact ih rest

/-- both source tuples of an equality along the telescope are full. -/
theorem Judge.fullBoth (d : Judge K B r Γ (.fieldsEqual a a' (bound (ds.map Prod.snd)) σ)) :
    a.Fits (ds.map Prod.fst) ∧ a'.Fits (ds.map Prod.fst) := by
  induction ds generalizing a a' σ with
  | nil => cases d; exact ⟨trivial, trivial⟩
  | cons _ ds ih => cases d with | consEq _ rest => exact ih rest

/-- a source tuple is equal to itself. -/
theorem Judge.fields_refl {es : List Entry} (d : Judge K B r Γ (.fields s es σ)) :
    Judge K B r Γ (.fieldsEqual s s es σ) := by
  induction es generalizing s σ with
  | nil => cases d; exact .nilEq
  | cons _ es ih => cases d with | cons one rest => exact .consEq (.reflexive one) (ih rest)

/-- a source function over a telescope takes the corresponding arguments. -/
theorem Judge.apps_type (fn : Judge K B r Γ (.typed t ((pis ds b).subst σ)))
    (args : Judge K B r Γ (.fields s (bound (ds.map Prod.snd)) σ)) :
    Judge K B r Γ (.typed (apps t (ds.map Prod.fst) s) (b.subst (s.spineSub σ))) := by
  induction ds generalizing s σ t with
  | nil => cases args; exact fn
  | cons d ds ih =>
    obtain ⟨k, A⟩ := d
    cases args with
    | cons x rest =>
      have whole : Judge K B r Γ (.typed t (.pi k (A.subst σ) ((pis ds b).subst σ.up))) := fn
      have applied := whole.app x
      rw [Tm.subst_up_inst] at applied
      exact ih applied rest

/-- equal source functions at equal source tuples. -/
theorem Judge.apps_equal (fn : Judge K B r Γ (.equal t t' ((pis ds b).subst σ)))
    (args : Judge K B r Γ (.fieldsEqual s s' (bound (ds.map Prod.snd)) σ)) :
    Judge K B r Γ (.equal (apps t (ds.map Prod.fst) s) (apps t' (ds.map Prod.fst) s')
      (b.subst (s.spineSub σ))) := by
  induction ds generalizing s s' σ t t' with
  | nil => cases args; exact fn
  | cons d ds ih =>
    obtain ⟨k, A⟩ := d
    cases args with
    | consEq x rest =>
      have whole : Judge K B r Γ (.equal t t' (.pi k (A.subst σ) ((pis ds b).subst σ.up))) := fn
      have applied := whole.appCong x
      rw [Tm.subst_up_inst] at applied
      exact ih applied rest

/-- **a pure abstraction over a telescope at source arguments** is equal to its body at the
arguments. -/
theorem Judge.lams_apps (shut : ClosedTypes r)
    (valid : Valid (load B r).sig Δ (bound (ds.map Prod.snd)))
    (type : IsType (load B r).sig (bindCtx ds Δ) b)
    (body : Judg (load B r).sig (bindCtx ds Δ) (.typed e b)) (fill : Fills K B r σ Δ Γ)
    (args : Judge K B r Γ (.fields a (bound (ds.map Prod.snd)) σ)) :
    Judge K B r Γ (.equal (apps ((lams ds e).subst σ) (ds.map Prod.fst) a)
      (e.subst (a.spineSub σ)) (b.subst (a.spineSub σ))) := by
  induction ds generalizing Δ σ a with
  | nil =>
    cases args
    exact .reflexive ((body.source rfl).subst shut fill)
  | cons d ds ih =>
    obtain ⟨k, A⟩ := d
    cases valid with
    | cons dom rest =>
      obtain ⟨i, dA⟩ := dom
      cases args with
      | cons x tail =>
        rw [bindCtx_cons] at type body
        have inner := ih (Δ := A :: Δ) rest type body (fill.cons x) tail
        obtain ⟨j, codomain⟩ := rest.pis_type type
        have under := fill.up (fun _ _ found => shut found) A
        have domain : Judge K B r Γ (.typed (A.subst σ) (.sort i)) :=
          (dA.source rfl).subst shut fill
        have results : Judge K B r (A.subst σ :: Γ) (.typed ((pis ds b).subst σ.up) (.sort j)) :=
          (codomain.source rfl).subst shut under
        have inside : Judge K B r (A.subst σ :: Γ)
            (.typed ((lams ds e).subst σ.up) ((pis ds b).subst σ.up)) :=
          ((Judg.lams rest type body).source rfl).subst shut under
        have first := Judge.beta (k := k) domain results inside x
        rw [Tm.subst_up_inst, Tm.subst_up_inst] at first
        exact .trans (.apps_equal (ds := ds) (b := b) first tail.fields_refl) inner

/-- every signature extends its base. -/
theorem WellFormed.base_extends (h : WellFormed K B r) :
    Extends B.program.sig (load B r).sig := by
  induction h with
  | base => exact .refl _
  | total _ fresh _ _ ih => exact ih.trans (.define _ _ fresh.1)
  | @block r Bl types F _ found check ih =>
    refine ih.trans ?_
    rw [load_block found]
    obtain ⟨families, primitives⟩ := (load B r).addBlock_tables (runtimeName r) Bl F types
    refine ⟨fun f => by rw [families]; exact f, fun f => by rw [primitives]; exact f,
      fun {g d} f => ?_, fun f => ?_⟩
    · refine ((load B r).addBlock_old (B := Bl) (runtimeName r) types fun j M m e => ?_).1.trans f
      rw [e, (check j M m).1.1] at f
      cases f
    · rw [(load B r).addBlock_operations (runtimeName r) Bl F types]; exact f
  | partials _ _ _ _ _ _ ih | fact _ _ _ _ _ ih => exact ih

/-- a primitive which the base offers is offered at every stage. -/
theorem WellFormed.offers (h : WellFormed K B r) (base : B.program.sig.Offers g q) :
    (load B r).sig.Offers g q :=
  base.extend h.base_extends

variable (h : (load B r).sig.Offers g q)
include h

/-- the defined name of the primitive, in the source calculus. -/
theorem Offered.name : Judge K B r Γ (.typed (.const g) (q.type.subst blank)) ∧
    Judge K B r Γ (.equal (.const g) (q.whole.subst blank) (q.type.subst blank)) :=
  ⟨h.name.1.source rfl, h.name.2.source rfl⟩

/-- **a call on source arguments has the result type at its arguments.** -/
theorem Offered.typed (args : Judge K B r Γ (.fields a (bound q.types) blank)) :
    Judge K B r Γ (.typed (.call g q.marks a) (q.result.instSpine a)) :=
  .call h.operation args.full (.apps_type (Offered.name h).1 args)

/-- **equal source arguments give equal calls.** -/
theorem Offered.equal (args : Judge K B r Γ (.fieldsEqual a a' (bound q.types) blank)) :
    Judge K B r Γ (.equal (.call g q.marks a) (.call g q.marks a') (q.result.instSpine a)) :=
  .callCong h.operation args.fullBoth.1 args.fullBoth.2
    (.apps_equal (.reflexive (Offered.name h).1) args)

/-- **a call on source arguments is equal to the term of the primitive at the arguments.** -/
theorem Offered.unfolds (shut : ClosedTypes r)
    (args : Judge K B r Γ (.fields a (bound q.types) blank)) :
    Judge K B r Γ (.equal (.call g q.marks a) (q.term.instSpine a) (q.result.instSpine a)) :=
  .trans (.callApps h.operation args.full (.apps_type (Offered.name h).1 args))
    (.trans (.apps_equal (Offered.name h).2 args.fields_refl)
      (.lams_apps shut h.checked.arguments h.checked.result h.checked.term .empty args))

end LambdaP.Full.Stages
