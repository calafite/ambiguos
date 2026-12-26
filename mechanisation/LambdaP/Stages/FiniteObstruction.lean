/-
author: Walter Linhares
created: 2026-12-26
modified: 2026-12-26
-/

import LambdaP.Stages.SetModel

/-!
# checking standardness of the raw closed-term model
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

variable {S : Signature}

/-- a constant motive from the unit type to the thunked numbers. -/
abbrev unitLazyMotive : Tm := .lam true unitType lazyType

/-- inspect a unit variable and return the first thunked number. -/
abbrev inspectUnit (u : Tm) : Tm :=
  .elim 2 0 .nil (.cons unitLazyMotive .nil) (.cons lz .nil) .nil u

/-- the constant motive is a type family. -/
theorem Families.unitLazyMotive_typed (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed unitLazyMotive (.pi true unitType (.sort 0))) :=
  .lam (h.unit_form _) .sort (h.lazy_form _)

/-- the constant motive computes to the thunked type. -/
theorem Families.unitLazyMotive_beta (h : Families S) {Γ : Ctx} {u : Tm}
    (du : Judg S Γ (.typed u unitType)) :
    Judg S Γ (.equal (.app true unitLazyMotive u) lazyType (.sort 0)) :=
  .beta (B := .sort 0) (h.unit_form _) .sort (h.lazy_form _) du

/-- the unit inspection is a thunked number. -/
theorem Families.inspectUnit (h : Families S) {Γ : Ctx} {u : Tm}
    (du : Judg S Γ (.typed u unitType)) : Judg S Γ (.typed (inspectUnit u) lazyType) := by
  have method : Judg S Γ (.typed lz (.app true unitLazyMotive star)) :=
    .conv (h.lz_typed _) (.symm (h.unitLazyMotive_beta (h.star_typed _)))
  have motive : Judg S Γ (.fields (.cons unitLazyMotive .nil)
      (motiveTele 2 Examples.unitFamily 0 0 Examples.unitFamily.members)
      (Tm.spineSub .nil blank)) :=
    .cons (h.unitLazyMotive_typed _) .nil
  have methods : Judg S Γ (.fields (.cons lz .nil) (methodTele 2 Examples.unitFamily)
      (Tm.spineSub (.cons unitLazyMotive .nil) (Tm.spineSub .nil blank))) :=
    .cons method .nil
  exact .conv (.elim (F := Examples.unitFamily) (l := 0) (motive := unitLazyMotive)
    h.unit rfl rfl .nil motive methods .nil du) (h.unitLazyMotive_beta du)

/-- inspecting the unit constructor returns the first thunked number. -/
theorem Families.inspectUnit_star (h : Families S) (Γ : Ctx) :
    Judg S Γ (.equal (LazyNat.inspectUnit star) lz lazyType) := by
  exact .iota (F := Examples.unitFamily) (C := ⟨[], .nil⟩) (method := lz)
    h.unit rfl rfl rfl trivial trivial (h.inspectUnit (h.star_typed _)) (h.lz_typed _)

/-- the unit type has no proper parallel reduct. -/
theorem unitType_par {u : Tm} (step : Par S unitType u) : u = unitType := by
  cases step with
  | data p ix => cases p; cases ix; rfl

/-- the first thunked constructor has no proper parallel reduct. -/
theorem lz_par {u : Tm} (step : Par S lz u) : u = lz := by
  cases step with
  | con p a => cases p; cases a; rfl

/-- the thunked type has no proper parallel reduct. -/
theorem lazyType_par {u : Tm} (step : Par S lazyType u) : u = lazyType := by
  cases step with
  | data p ix => cases p; cases ix; rfl

/-- the constant motive has no proper parallel reduct. -/
theorem unitLazyMotive_par {u : Tm} (step : Par S unitLazyMotive u) : u = unitLazyMotive := by
  cases step with
  | lam a b => rw [unitType_par a, lazyType_par b]

/-- inspection of a unit variable has no proper parallel reduct. -/
theorem inspectUnit_par {u : Tm} (step : Par S (inspectUnit (.var 0)) u) :
    u = inspectUnit (.var 0) := by
  cases step with
  | elim p ms hs ix s =>
    cases p
    cases ix
    cases s
    cases ms with
    | cons m rest =>
      cases rest
      cases hs with
      | cons z rest =>
        cases rest
        rw [unitLazyMotive_par m, lz_par z]

/-- a constant thunked successor. -/
abbrev plainLazy : Tm := ls (.lam true unitType lz)

/-- a successor whose thunk inspects its unit argument. -/
abbrev inspectedLazy : Tm := ls (.lam true unitType (inspectUnit (.var 0)))

/-- the constant successor is typed. -/
theorem Families.plainLazy_typed (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed plainLazy lazyType) :=
  h.ls_typed (.lam (h.unit_form _) (h.lazy_form _) (h.lz_typed _))

/-- the inspecting successor is typed. -/
theorem Families.inspectedLazy_typed (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed inspectedLazy lazyType) :=
  h.ls_typed (.lam (h.unit_form _) (h.lazy_form _) (h.inspectUnit (.var .here)))

/-- the two different thunks give equal results at the unit constructor. -/
theorem Families.thunks_agree (h : Families S) (Γ : Ctx) :
    Judg S Γ (.equal (.app true (.lam true unitType lz) star)
      (.app true (.lam true unitType (LazyNat.inspectUnit (.var 0))) star) lazyType) := by
  have left : Judg S Γ (.equal (.app true (.lam true unitType lz) star) lz lazyType) :=
    .beta (h.unit_form _) (h.lazy_form _) (h.lz_typed _) (h.star_typed _)
  have right : Judg S Γ (.equal (.app true (.lam true unitType (LazyNat.inspectUnit (.var 0))) star)
      lz lazyType) :=
    .trans (.beta (h.unit_form _) (h.lazy_form _) (h.inspectUnit (.var .here)) (h.star_typed _))
      (h.inspectUnit_star _)
  exact .trans left (.symm right)

/-- the constant successor has no proper parallel reduct. -/
theorem plainLazy_par {u : Tm} (step : Par S plainLazy u) : u = plainLazy := by
  cases step with
  | con p a =>
    cases p
    cases a with
    | cons f rest =>
      cases rest
      cases f with
      | lam dom body => rw [unitType_par dom, lz_par body]

/-- the inspecting successor has no proper parallel reduct. -/
theorem inspectedLazy_par {u : Tm} (step : Par S inspectedLazy u) : u = inspectedLazy := by
  cases step with
  | con p a =>
    cases p
    cases a with
    | cons f rest =>
      cases rest
      cases f with
      | lam dom body => rw [unitType_par dom, inspectUnit_par body]

/-- a term with no proper parallel reduct has no proper multistep reduct. -/
theorem Pars.fixed_of_par {t u : Tm} (steps : Pars S t u) :
    (∀ v, Par S t v → v = t) → u = t := by
  induction steps with
  | refl => intro _; rfl
  | step first rest ih =>
    intro fixed
    have eq := fixed _ first
    subst eq
    exact ih fixed

/-- the two thunked successors are not raw convertible. -/
theorem plainLazy_not_convertible : ¬ Conv S plainLazy inspectedLazy := by
  rintro ⟨u, p, q⟩
  have one := Pars.fixed_of_par p (fun _ => plainLazy_par)
  have two := Pars.fixed_of_par q (fun _ => inspectedLazy_par)
  have eq := one.symm.trans two
  cases eq

/-- every quoted standard thunked number has no proper parallel reduct. -/
theorem Lazy.quote_par (a : Lazy) : ∀ {u : Tm}, Par S a.quote u → u = a.quote := by
  induction a with
  | lz => exact fun step => lz_par step
  | ls g ih =>
    intro u step
    cases step with
    | con p a =>
      cases p
      cases a with
      | cons f rest =>
        cases rest
        cases f with
        | lam dom body => rw [unitType_par dom, ih () body]; rfl

/-- a unit-inspecting successor is not the quotation of any standard thunked number. -/
theorem inspectedLazy_ne_quote (a : Lazy) : inspectedLazy ≠ a.quote := by
  cases a with
  | lz => intro eq; cases eq
  | ls g =>
    cases h : g () with
    | lz => intro eq; simp [Lazy.quote, h] at eq
    | ls g' => intro eq; simp [Lazy.quote, h] at eq

/-- the unit-inspecting successor is not convertible to any quoted standard number. -/
theorem inspectedLazy_not_quote (a : Lazy) : ¬ Conv S inspectedLazy a.quote := by
  rintro ⟨u, left, right⟩
  have l := Pars.fixed_of_par left (fun _ => inspectedLazy_par)
  have r := Pars.fixed_of_par right (fun _ => Lazy.quote_par a)
  exact inspectedLazy_ne_quote a (l.symm.trans r)

/-- the raw quotient has a typed thunked element not represented by any quotation. -/
theorem finite_lazy_quote_incomplete (N : Nat) :
    ¬ ∀ x : FiniteCarrier N lazyType, ∃ a : Lazy,
      x = FiniteCarrier.term ((goal_families N).quote_lazy a []) := by
  intro all
  obtain ⟨a, same⟩ := all (FiniteCarrier.term ((goal_families N).inspectedLazy_typed []))
  have classes := congrArg Subtype.val same
  have conv : Conv (goal N) inspectedLazy a.quote :=
    @Quotient.exact Tm (FiniteClass.setoid N) _ _ classes
  exact inspectedLazy_not_quote a conv

/-- the raw finite model cannot satisfy the standard lazy constructor laws. -/
theorem finiteModel_not_standard (N : Nat) : ¬ Nonempty (finiteModel N).Standard := by
  rintro ⟨h⟩
  let T := Judge strict base (omega N)
  let c : Contexts T [thunkType] :=
    .cons .nil (((families_in (omega N)).thunk_form []).source rfl)
  let dvar : T [thunkType] (.typed (.var 0) thunkType.shift) := .var .here
  let dl : T [thunkType] (.typed (ls (.var 0)) lazyType) :=
    (Term.ls (.var 0 rfl) : Term [.thunk] .lazy).typed N
  let df : T [thunkType] (.typed (.app true (.var 0) star) lazyType) :=
    (Term.force (.var 0 rfl) .star : Term [.thunk] .lazy).typed N
  let dg1 : T [] (.typed (.lam true unitType lz) thunkType) :=
    (Judg.lam ((families_in (omega N)).unit_form []) ((families_in (omega N)).lazy_form _)
      ((families_in (omega N)).lz_typed _)).source rfl
  let dg2 : T [] (.typed (.lam true unitType (inspectUnit (.var 0))) thunkType) :=
    (Judg.lam ((families_in (omega N)).unit_form []) ((families_in (omega N)).lazy_form _)
      ((families_in (omega N)).inspectUnit (.var .here))).source rfl
  let e := FiniteEnv.nil N
  let g1 := finiteTm dg1 e
  let g2 := finiteTm dg2 e
  let q1 := finiteExt e g1
  let q2 := finiteExt e g2
  let y1 := finiteTm dl q1
  let y2 := finiteTm dl q2
  let z1 := finiteTm df q1
  let z2 := finiteTm df q2
  have ls1 := h.lazy_ls c dl df g1 y1 z1 HEq.rfl HEq.rfl
  have ls2 := h.lazy_ls c dl df g2 y2 z2 HEq.rfl HEq.rfl
  have var1 := eq_of_heq (finiteTm_newest c dvar e g1)
  have var2 := eq_of_heq (finiteTm_newest c dvar e g2)
  have raw1 : Conv (goal N) ((FiniteEnv.rep q1).val 0) (.lam true unitType lz) :=
    @Quotient.exact Tm (FiniteClass.setoid N) _ _ (congrArg Subtype.val var1)
  have raw2 : Conv (goal N) ((FiniteEnv.rep q2).val 0)
      (.lam true unitType (inspectUnit (.var 0))) :=
    @Quotient.exact Tm (FiniteClass.setoid N) _ _ (congrArg Subtype.val var2)
  have app1 := raw1.map (f := fun t => .app true t star) (fun p => .app p (.rfl' _))
  have app2 := raw2.map (f := fun t => .app true t star) (fun p => .app p (.rfl' _))
  have agree := ((goal_families N).thunks_agree []).converts
  have samez : z1 = z2 := by
    apply Subtype.ext
    exact Quot.sound (app1.trans (agree.trans app2.symm))
  have samey : y1 = y2 := h.lazy_injective _ _ (by rw [ls1, ls2, samez])
  have con1 := raw1.map (f := ls) (fun p => .con .nil (.cons p .nil))
  have con2 := raw2.map (f := ls) (fun p => .con .nil (.cons p .nil))
  have middle : Conv (goal N) (ls ((FiniteEnv.rep q1).val 0))
      (ls ((FiniteEnv.rep q2).val 0)) :=
    @Quotient.exact Tm (FiniteClass.setoid N) _ _ (congrArg Subtype.val samey)
  exact plainLazy_not_convertible (con1.symm.trans (middle.trans con2))

end LambdaP.Full.Stages.LazyNat
