/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-25
-/

import LambdaP.Stages.Remarks
import LambdaP.Full.Examples

/-!
# thunked natural numbers with a partial constant

the base has the booleans, the natural numbers, the unit type and the thunked numbers `LZ` and
`LS (Unit -> LazyNat)`. the partial constant returns `LS` of itself, with the witness which returns
`LZ`. the total test asks whether a thunked number has at least a given number of successors. for
each number a run fact says that the test succeeds at the constant.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

open LambdaP.Full.PlainExamples
open LambdaP.Full.Computation (naturals)
open LambdaP.Full.Stages.Tight (natType zero succ numeral Naturals natValue natCode)

variable {S : Signature} {Γ : Ctx}

/-! ## the base -/

/-- the unit type. -/
abbrev unitType : Tm := .data 2 0 .nil .nil

/-- the value of the unit type. -/
abbrev star : Tm := .con 2 0 0 .nil .nil

/-- the thunked numbers. -/
def lazyFamily : Family :=
  ⟨[], 0, [⟨[], [⟨[], .nil⟩, ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩]⟩]⟩

/-- the type of the thunked numbers. -/
abbrev lazyType : Tm := .data 3 0 .nil .nil

/-- the functions from the unit type to the thunked numbers. -/
abbrev thunkType : Tm := .pi true unitType lazyType

/-- the first constructor. -/
abbrev lz : Tm := .con 3 0 0 .nil .nil

/-- the constructor of a thunk. -/
abbrev ls (g : Tm) : Tm := .con 3 0 1 .nil (.cons g .nil)

/-- the four families. -/
def signature : Signature :=
  ((PlainExamples.signature.family 1 naturals).family 2 Examples.unitFamily).family 3 lazyFamily

/-- the base has no table. -/
def base : Base := ⟨⟨signature, fun _ => none⟩, fun _ _ => none⟩

/-! ## the test -/

/-- the type of the test under its first argument. -/
abbrev testType : Tm := .pi true lazyType boolType

/-- the motive of the recursion on the number. -/
abbrev motive : Tm := .lam true natType testType

/-- the motive of the case on the thunked number. -/
abbrev caseMotive : Tm := .lam true lazyType boolType

/-- the methods of the case: `False` at `LZ`, and a test applied to the value of the thunk. -/
abbrev caseMethods (test : Tm) : Tm :=
  .cons falsity (.cons (.lam true thunkType (.lam true
    (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
      (.app true test.shift.shift (.app true (.var 1) star)))) .nil)

/-- the case on a thunked number. -/
abbrev caseOf (test a : Tm) : Tm :=
  .split 3 0 .nil (.cons caseMotive .nil) (caseMethods test) .nil a

/-- the methods of the recursion: the constant `True`, and the case with the previous test. -/
abbrev methods : Tm :=
  .cons (.lam true lazyType truth) (.cons (.lam true natType (.lam true testType
    (.lam true lazyType (caseOf (.var 1) (.var 0))))) .nil)

/-- the recursion on the number. -/
abbrev atLeast (n : Tm) : Tm := .elim 1 0 .nil (.cons motive .nil) methods .nil n

/-- the body of the test. -/
abbrev testBody : Tm := .lam true natType (atLeast (.var 0))

/-- the type of the test. -/
abbrev testFun : Tm := .pi true natType testType

/-- the test applied to two terms. the test is the total constant zero. -/
abbrev test (n a : Tm) : Tm := .app true (.app true (.const 0) n) a

/-! ## the stages -/

/-- the partial constant. -/
abbrev nonstandard : Tm := .const 1

/-- its body: `LS` of the constant itself. -/
abbrev body (c : Tm) : Tm := .lam true unitType (ls c)

/-- its witness, which returns `LZ`. -/
abbrev witness : Tm := .lam true unitType lz

/-- the block of the partial constant. -/
def block : List Partial := [⟨1, thunkType, witness, body nonstandard⟩]

/-- the test and the partial constant. -/
def common : Stages := [.partials block, .total 0 testFun testBody]

/-- the partial thunked number. -/
abbrev infinite : Tm := .app true nonstandard star

/-- the test of the partial number at a number. -/
abbrev check (n : Nat) : Tm := test (numeral n) infinite

/-! ## typing and equations in the pure target -/

/-- a signature with the four families. -/
structure Families (S : Signature) : Prop where
  numbers : Naturals S
  unit : S.families 2 = some Examples.unitFamily
  lazy : S.families 3 = some lazyFamily

/-- the thunked numbers need only the unit type. -/
theorem lazy_checked (unit : S.families 2 = some Examples.unitFamily) : lazyFamily.Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => Examples.no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, lazyFamily]; intros; assumption
  · intro Δ t d
    cases d with
    | index m h => simp [lazyFamily] at m; subst m; exact Examples.no_split h
    | ordinary m c h =>
      simp [lazyFamily] at m; subst m; simp at c
      rcases c with rfl | rfl
      · exact Examples.no_split h
      · obtain ⟨_, eq, _⟩ := Examples.split_one h; cases eq
    | domain m c h split =>
      simp [lazyFamily] at m; subst m; simp at c
      rcases c with rfl | rfl
      · exact Examples.no_split h
      · obtain ⟨rfl, eq, _⟩ := Examples.split_one h
        cases eq
        obtain ⟨rfl, rfl, _⟩ := Examples.split_one split
        exact (Examples.unit_checked _).form unit rfl .nil .nil
  · intro Δ N ix d
    cases d with
    | child m c h found =>
      simp [lazyFamily] at m; subst m; simp at c
      rcases c with rfl | rfl
      · exact Examples.no_split h
      · obtain ⟨rfl, eq, _⟩ := Examples.split_one h
        cases eq
        cases found
        exact .nil
    | result m c =>
      simp [lazyFamily] at m; subst m; simp at c
      rcases c with rfl | rfl <;> exact .nil

namespace Families

/-- the unit type is a type. -/
theorem unit_form (h : Families S) (Γ : Ctx) : Judg S Γ (.typed unitType (.sort 0)) :=
  (Examples.unit_checked _).form h.unit rfl .nil .nil

/-- the thunked numbers are a type. -/
theorem lazy_form (h : Families S) (Γ : Ctx) : Judg S Γ (.typed lazyType (.sort 0)) :=
  (lazy_checked h.unit).form h.lazy rfl .nil .nil

/-- the thunks are a type. -/
theorem thunk_form (h : Families S) (Γ : Ctx) : Judg S Γ (.typed thunkType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.unit_form _) (h.lazy_form _)

/-- the booleans are a type. -/
theorem bool_form (h : Families S) (Γ : Ctx) : Judg S Γ (.typed boolType (.sort 0)) :=
  h.numbers.bool Γ

/-- the tests of thunked numbers are a type. -/
theorem test_form (h : Families S) (Γ : Ctx) : Judg S Γ (.typed testType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.lazy_form _) (h.bool_form _)

/-- the value of the unit type is typed. -/
theorem star_typed (h : Families S) (Γ : Ctx) : Judg S Γ (.typed star unitType) :=
  .con (F := Examples.unitFamily) (C := ⟨[], .nil⟩) h.unit rfl rfl .nil .nil (h.unit_form Γ)

/-- `LZ` is typed. -/
theorem lz_typed (h : Families S) (Γ : Ctx) : Judg S Γ (.typed lz lazyType) :=
  .con (F := lazyFamily) (C := ⟨[], .nil⟩) h.lazy rfl rfl .nil .nil (h.lazy_form Γ)

/-- `LS` of a thunk is typed. -/
theorem ls_typed (h : Families S) {g : Tm} (d : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.typed (ls g) lazyType) :=
  .con (F := lazyFamily) (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩) h.lazy rfl rfl
    .nil (.cons d .nil) (h.lazy_form Γ)

/-- `LS` respects equal thunks. -/
theorem ls_equal (h : Families S) {g g' : Tm} (d : Judg S Γ (.equal g g' thunkType)) :
    Judg S Γ (.equal (ls g) (ls g') lazyType) :=
  .conCong (F := lazyFamily) (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩) h.lazy rfl
    rfl .nilEq (.consEq d .nilEq) (h.lazy_form Γ)

/-- the value of a thunk. -/
theorem force_typed (h : Families S) {g : Tm} (d : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.typed (.app true g star) lazyType) := .app (B := lazyType) d (h.star_typed _)

/-- the motive of the case is a function into the universe. -/
theorem case_motive (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed caseMotive (.pi true lazyType (.sort 0))) :=
  .lam (h.lazy_form _) .sort (h.bool_form _)

/-- the motive of the case is the booleans. -/
theorem at_case (h : Families S) {a : Tm} (d : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.equal (.app true caseMotive a) boolType (.sort 0)) :=
  .beta (B := .sort 0) (h.lazy_form _) .sort (h.bool_form _) d

/-- the type of the recursion hypothesis is a type. -/
theorem hyp_form (h : Families S) {g : Tm} (d : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.typed (.pi true unitType (.app true caseMotive (.app true g.shift (.var 0))))
      (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.unit_form _) (.app (B := .sort 0) (h.case_motive _)
    (.app (B := lazyType) (d.weaken _) (.var .here)))

/-- the method of the case under the binder of the thunk. -/
theorem case_inner (h : Families S) {t : Tm} (dt : Judg S Γ (.typed t testType)) :
    Judg S (thunkType :: Γ) (.typed (.lam true
      (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
        (.app true t.shift.shift (.app true (.var 1) star)))
      (.pi true (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0)))) boolType))
          :=
  .lam (h.hyp_form (g := .var 0) (.var .here)) (h.bool_form _)
    (.app (B := boolType) ((dt.weaken _).weaken _) (h.force_typed (.var (.there .here))))

/-- the type of the method under the binder of the thunk. -/
theorem case_result (h : Families S) (Γ : Ctx) : Judg S (thunkType :: Γ)
    (.typed (.pi true (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
      boolType) (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.hyp_form (g := .var 0) (.var .here)) (h.bool_form _)

/-- the method of the case at `LS`, with a boolean result. -/
theorem case_method (h : Families S) {t : Tm} (dt : Judg S Γ (.typed t testType)) :
    Judg S Γ (.typed (.lam true thunkType (.lam true
      (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
        (.app true t.shift.shift (.app true (.var 1) star))))
      (.pi true thunkType (.pi true
        (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0)))) boolType))) :=
  .lam (h.thunk_form _) (h.case_result _) (h.case_inner dt)

/-- the motive and the methods of the case are typed. -/
theorem case_parts (h : Families S) {t : Tm} (dt : Judg S Γ (.typed t testType)) :
    Judg S Γ (.fields (.cons caseMotive .nil) (motiveTele 3 lazyFamily 0 0 lazyFamily.members)
      (Tm.spineSub .nil blank)) ∧
    Judg S Γ (.fields (caseMethods t) (methodTele 3 lazyFamily)
      (Tm.spineSub (.cons caseMotive .nil) (Tm.spineSub .nil blank))) := by
  have step : Judg S Γ (.typed (.lam true thunkType (.lam true
      (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
        (.app true t.shift.shift (.app true (.var 1) star))))
      (.pi true thunkType (.pi true
        (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
          (.app true caseMotive (ls (.var 1)))))) :=
    .conv (h.case_method dt) (.piCong (.reflexive (h.thunk_form _)) (.piCong
      (.reflexive (h.hyp_form (g := .var 0) (.var .here)))
      (.symm (h.at_case (h.ls_typed (.var (.there .here)))))))
  exact ⟨.cons (h.case_motive _) .nil, .cons (.conv (boolRules h.numbers.booleans _).2.2
    (.symm (h.at_case (h.lz_typed _)))) (.cons step .nil)⟩

/-- the recursor of the case is a boolean. -/
theorem case_elim (h : Families S) {t a : Tm} (dt : Judg S Γ (.typed t testType))
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.typed (.elim 3 0 .nil (.cons caseMotive .nil)
      (caseMethods t) .nil a) (.app true caseMotive a)) :=
  .elim (F := lazyFamily) (l := 0) (motive := caseMotive) h.lazy rfl rfl .nil (h.case_parts dt).1
    (h.case_parts dt).2 .nil da

/-- the source case is a boolean. -/
theorem case_typed (h : Families S) {t a : Tm} (dt : Judg S Γ (.typed t testType))
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.typed (caseOf t a) boolType) :=
  .conv (.split (F := lazyFamily) (l := 0) (motive := caseMotive) h.lazy rfl rfl .nil
    (h.case_parts dt).1 (h.case_parts dt).2 .nil da) (h.at_case da)

/-- the source case is its recursor. -/
theorem case_unfold (h : Families S) {t a : Tm} (dt : Judg S Γ (.typed t testType))
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.equal (caseOf t a)
      (.elim 3 0 .nil (.cons caseMotive .nil) (caseMethods t) .nil a) boolType) :=
  .splitElim (h.case_typed dt da) (.conv (h.case_elim dt da) (h.at_case da))

/-- the case at `LZ` is `False`. -/
theorem case_lz (h : Families S) {t : Tm} (dt : Judg S Γ (.typed t testType)) :
    Judg S Γ (.equal (caseOf t lz) falsity boolType) :=
  .trans (h.case_unfold dt (h.lz_typed _)) (.iota (F := lazyFamily) (C := ⟨[], .nil⟩)
    (method := falsity) h.lazy rfl rfl rfl trivial trivial
    (.conv (h.case_elim dt (h.lz_typed _)) (h.at_case (h.lz_typed _)))
    (boolRules h.numbers.booleans _).2.2)

/-- the methods of the case under one more binder. -/
theorem methods_shift (t : Tm) : (caseMethods t).shift = caseMethods t.shift := by
  have twice : (t.shift.shift).rename (Ren.up (Ren.up Nat.succ)) = t.shift.shift.shift := by
    rw [Tm.shift_rename, Tm.shift_rename]
  change Tm.cons falsity (.cons (.lam true thunkType (.lam true _ (.app true
    ((t.shift.shift).rename (Ren.up (Ren.up Nat.succ))) (.app true (.var 1) star)))) .nil) = _
  rw [twice]
  rfl

/-- the reduct of the case at `LS`. -/
theorem case_reduct (t g m : Tm) :
    elimReduct 3 lazyFamily ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩ .nil
      (.cons caseMotive .nil) (caseMethods t) (.cons g .nil) m =
      .app true (.app true m g) (.lam true unitType (.elim 3 0 .nil (.cons caseMotive .nil)
        (caseMethods t.shift) .nil (.app true g.shift (.var 0)))) := by
  rw [← methods_shift]
  rfl

/-- the case at `LS` is the test at the value of the thunk. -/
theorem case_ls (h : Families S) {t g : Tm} (dt : Judg S Γ (.typed t testType))
    (dg : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.equal (caseOf t (ls g)) (.app true t (.app true g star)) boolType) := by
  have hyp : Judg S Γ (.typed (.lam true unitType (.elim 3 0 .nil (.cons caseMotive .nil)
      (caseMethods t.shift) .nil (.app true g.shift (.var 0))))
      (.pi true unitType (.app true caseMotive (.app true g.shift (.var 0))))) :=
    .lam (h.unit_form _) (.app (B := .sort 0) (h.case_motive _) (.app (B := lazyType) (dg.weaken _)
      (.var .here))) (h.case_elim (dt.weaken _) (.app (B := lazyType) (dg.weaken _) (.var .here)))
  have method := h.case_method dt
  have first := Judg.beta (k := true) (h.thunk_form _) (h.case_result _) (h.case_inner dt) dg
  have second := Judg.beta (k := true) (B := boolType) (h.hyp_form dg) (h.bool_form _)
    (.app (B := boolType) (dt.weaken _) (h.force_typed (dg.weaken _))) hyp
  have one : ((Tm.lam true (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
      (.app true t.shift.shift (.app true (.var 1) star))).inst g) =
      .lam true (.pi true unitType (.app true caseMotive (.app true g.shift (.var 0))))
        (.app true t.shift (.app true g.shift star)) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_up, Tm.shift_subst_cons, Tm.subst_var]
    rfl
  have two :
      ((Tm.app true t.shift (.app true g.shift star)).inst (.lam true unitType (.elim 3 0 .nil
      (.cons caseMotive .nil) (caseMethods t.shift) .nil (.app true g.shift (.var 0))))) =
      .app true t (.app true g star) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_cons, Tm.subst_var]
  rw [one] at first
  rw [two] at second
  have applied : Judg S Γ (.typed (.app true (.app true (.lam true thunkType (.lam true
      (.pi true unitType (.app true caseMotive (.app true (.var 1) (.var 0))))
        (.app true t.shift.shift (.app true (.var 1) star)))) g) (.lam true unitType (.elim 3 0 .nil
          (.cons caseMotive .nil) (caseMethods t.shift) .nil (.app true g.shift (.var 0)))))
              boolType) :=
    .app (B := boolType) (.app (B := .pi true (.pi true unitType (.app true caseMotive
      (.app true (.var 1) (.var 0)))) boolType) method dg) hyp
  have step := Judg.iota (F := lazyFamily) (p := .nil) (a := .cons g .nil)
    (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩) h.lazy rfl rfl rfl trivial trivial
    (.conv (h.case_elim dt (h.ls_typed dg)) (h.at_case (h.ls_typed dg)))
    (by rw [case_reduct]; exact applied)
  rw [case_reduct] at step
  exact .trans (h.case_unfold dt (h.ls_typed dg)) (.trans step
    (.trans (.appCong (B := boolType) first (.reflexive hyp)) second))

/-! ### the recursion on the number -/

/-- the motive of the recursion is a function into the universe. -/
theorem rec_motive (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed motive (.pi true natType (.sort 0))) :=
  .lam (h.numbers.type _) .sort (h.test_form _)

/-- the motive of the recursion is the type of tests. -/
theorem at_motive (h : Families S) {n : Tm} (d : Judg S Γ (.typed n natType)) :
    Judg S Γ (.equal (.app true motive n) testType (.sort 0)) :=
  .beta (B := .sort 0) (h.numbers.type _) .sort (h.test_form _) d

/-- the test for a successor, with the previous test under its binder. -/
abbrev next (t : Tm) : Tm := .lam true lazyType (caseOf t.shift (.var 0))

/-- the test for a successor is a test. -/
theorem next_typed (h : Families S) {t : Tm} (dt : Judg S Γ (.typed t testType)) :
    Judg S Γ (.typed (next t) testType) :=
  .lam (h.lazy_form _) (h.bool_form _) (h.case_typed (dt.weaken _) (.var .here))

/-- the method of the recursion at a successor. -/
abbrev recStep : Tm := .lam true natType (.lam true testType (next (.var 0)))

/-- the method of the recursion at a successor is typed. -/
theorem step_typed (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed recStep (.pi true natType (.pi true testType testType))) :=
  .lam (h.numbers.type _) (.pi (i := 0) (j := 0) (h.test_form _) (h.test_form _))
    (.lam (h.test_form _) (h.test_form _) (h.next_typed (.var .here)))

/-- the constant test. -/
abbrev always : Tm := .lam true lazyType truth

/-- the constant test is typed. -/
theorem always_typed (h : Families S) (Γ : Ctx) : Judg S Γ (.typed always testType) :=
  .lam (h.lazy_form _) (h.bool_form _) (boolRules h.numbers.booleans _).2.1

/-- the recursion is a test. -/
theorem rec_elim (h : Families S) {n : Tm} (dn : Judg S Γ (.typed n natType)) :
    Judg S Γ (.typed (atLeast n) testType) := by
  have step : Judg S Γ (.typed recStep (.pi true natType (.pi true (.app true motive (.var 0))
      (.app true motive (succ (.var 1)))))) :=
    .conv (h.step_typed _) (.piCong (.reflexive (h.numbers.type _)) (.piCong
      (.symm (h.at_motive (.var .here)))
      (.symm (h.at_motive (h.numbers.succ (.var (.there .here)))))))
  exact .conv (.elim (F := naturals) (l := 0) (motive := motive) h.numbers.numbers rfl rfl .nil
    (.cons (h.rec_motive _) .nil) (.cons (.conv (h.always_typed _)
      (.symm (h.at_motive (h.numbers.zero _)))) (.cons step .nil)) .nil dn) (h.at_motive dn)

/-- the recursion at zero is the constant test. -/
theorem rec_zero (h : Families S) (Γ : Ctx) :
    Judg S Γ (.equal (atLeast zero) always testType) :=
  .iota (F := naturals) (C := ⟨[], .nil⟩) (method := always) h.numbers.numbers rfl rfl rfl trivial
    trivial (h.rec_elim (h.numbers.zero _)) (h.always_typed _)

/-- the recursion at a successor is the case with the previous test. -/
theorem rec_succ (h : Families S) {n : Tm} (dn : Judg S Γ (.typed n natType)) :
    Judg S Γ (.equal (atLeast (succ n)) (next (atLeast n)) testType) := by
  have reduct : elimReduct 1 naturals ⟨[.recursive true [] 0 .nil], .nil⟩ .nil
      (.cons motive .nil) methods (.cons n .nil) recStep =
      .app true (.app true recStep n) (atLeast n) := by
    change Tm.app true (.app true recStep n) (Tm.elim 1 0 .nil (Tm.rename (fun i => i) _)
      (Tm.rename (fun i => i) _) .nil (Tm.rename (fun i => i) _)) = _
    simp only [Tm.rename_id]
    rfl
  have dt := h.rec_elim dn
  have applied : Judg S Γ (.typed (.app true (.app true recStep n) (atLeast n)) testType) :=
    .app (B := testType) (.app (B := .pi true testType testType) (h.step_typed _) dn) dt
  have step := Judg.iota (F := naturals) (p := .nil) (a := .cons n .nil)
    (C := ⟨[.recursive true [] 0 .nil], .nil⟩) (method := recStep) h.numbers.numbers rfl rfl rfl
    trivial trivial (h.rec_elim (h.numbers.succ dn)) (reduct ▸ applied)
  rw [reduct] at step
  have first : Judg S Γ (.equal (.app true recStep n) (.lam true testType (next (.var 0)))
      (.pi true testType testType)) :=
    .beta (B := .pi true testType testType) (h.numbers.type _)
      (.pi (i := 0) (j := 0) (h.test_form _) (h.test_form _))
      (.lam (h.test_form _) (h.test_form _) (h.next_typed (.var .here))) dn
  have second := Judg.beta (k := true) (B := testType) (h.test_form Γ) (h.test_form _)
    (h.next_typed (.var .here)) dt
  exact .trans step (.trans (.appCong (B := testType) first (.reflexive dt)) second)

/-! ### the equations of the test -/

/-- the test is a total constant of the signature. -/
abbrev Defined (S : Signature) : Prop := S.definitions 0 = some (testFun, testBody)

/-- the body of the test is typed. -/
theorem body_typed (h : Families S) (Γ : Ctx) : Judg S Γ (.typed testBody testFun) :=
  .lam (h.numbers.type _) (h.test_form _) (h.rec_elim (.var .here))

/-- the type of the test is a type. -/
theorem fun_form (h : Families S) (Γ : Ctx) : Judg S Γ (.typed testFun (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.numbers.type _) (h.test_form _)

/-- the test is a function of a number and a thunked number. -/
theorem const_typed (h : Families S) (found : Defined S) (Γ : Ctx) :
    Judg S Γ (.typed (.const 0) testFun) :=
  .const found (h.fun_form []).scoped (h.body_typed []).scoped (h.fun_form _) (h.body_typed _)

/-- a test is a boolean. -/
theorem test_typed (h : Families S) (found : Defined S) {n a : Tm}
    (dn : Judg S Γ (.typed n natType)) (da : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.typed (test n a) boolType) :=
  .app (B := boolType) (.app (B := testType) (h.const_typed found _) dn) da

/-- the test at a number is the recursion. -/
theorem test_unfold (h : Families S) (found : Defined S) {n a : Tm}
    (dn : Judg S Γ (.typed n natType)) (da : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.equal (test n a) (.app true (atLeast n) a) boolType) := by
  have unfold : Judg S Γ (.equal (.const 0) testBody testFun) :=
    .unfold found (h.fun_form []).scoped (h.body_typed []).scoped (h.fun_form _) (h.body_typed _)
  have one : Judg S Γ (.equal (.app true testBody n) (atLeast n) testType) :=
    .beta (B := testType) (h.numbers.type _) (h.test_form _) (h.rec_elim (.var .here)) dn
  exact .appCong (B := boolType) (.trans (.appCong (B := testType) unfold (.reflexive dn)) one)
    (.reflexive da)

/-- **every thunked number has at least zero successors.** -/
theorem test_zero (h : Families S) (found : Defined S) {a : Tm}
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.equal (test zero a) truth boolType) :=
  .trans (h.test_unfold found (h.numbers.zero _) da) (.trans (.appCong (B := boolType)
    (h.rec_zero _) (.reflexive da)) (.beta (B := boolType) (h.lazy_form _) (h.bool_form _)
      (boolRules h.numbers.booleans _).2.1 da))

/-- the test at a successor is the case with the previous test. -/
theorem test_succ (h : Families S) (found : Defined S) {n a : Tm}
    (dn : Judg S Γ (.typed n natType)) (da : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.equal (test (succ n) a) (caseOf (atLeast n) a) boolType) := by
  have dt := h.rec_elim dn
  have last := Judg.beta (k := true) (B := boolType) (h.lazy_form Γ) (h.bool_form _)
    (h.case_typed (dt.weaken lazyType) (.var .here)) da
  have inst : (caseOf (atLeast n).shift (.var 0)).inst a = caseOf (atLeast n) a := by
    have up : ((atLeast n).shift.shift.shift).subst (Sub.up (Sub.up (Sub.cons a Tm.var))) =
        (atLeast n).shift.shift := by
      rw [Tm.shift_subst_up, Tm.shift_subst_up, Tm.shift_subst_cons, Tm.subst_var]
    change Tm.split 3 0 .nil (.cons caseMotive .nil) (.cons falsity (.cons (.lam true thunkType
      (.lam true _ (.app true (((atLeast n).shift.shift.shift).subst
        (Sub.up (Sub.up (Sub.cons a Tm.var)))) (.app true (.var 1) star)))) .nil)) .nil a = _
    rw [up]
    rfl
  rw [inst] at last
  exact .trans (h.test_unfold found (h.numbers.succ dn) da) (.trans (.appCong (B := boolType)
    (h.rec_succ dn) (.reflexive da)) last)

/-- **`LZ` has no successor.** -/
theorem test_lz (h : Families S) (found : Defined S) {n : Tm} (dn : Judg S Γ (.typed n natType)) :
    Judg S Γ (.equal (test (succ n) lz) falsity boolType) :=
  .trans (h.test_succ found dn (h.lz_typed _)) (h.case_lz (h.rec_elim dn))

/-- **`LS` of a thunk has one successor more than the value of the thunk.** -/
theorem test_ls (h : Families S) (found : Defined S) {n g : Tm}
    (dn : Judg S Γ (.typed n natType)) (dg : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.equal (test (succ n) (ls g)) (test n (.app true g star)) boolType) :=
  .trans (h.test_succ found dn (h.ls_typed dg)) (.trans (h.case_ls (h.rec_elim dn) dg)
    (.symm (h.test_unfold found dn (h.force_typed dg))))

end Families

/-! ## the signatures with run facts -/

/-- the cost of the test at a number. -/
def cost (n : Nat) : Nat := 11 * n + 11

/-- the signature with the facts for all numbers below a bound. -/
def omega : Nat → Stages
  | 0 => common
  | N + 1 => .fact (check N) (cost N) :: omega N

/-- a run fact adds no constant and no table. -/
theorem omega_load (N : Nat) : load base (omega N) = load base common := by
  induction N with
  | zero => rfl
  | succ N ih => exact ih

/-- a run fact changes no runtime name. -/
theorem omega_code (N : Nat) (t : Tm) :
    sourceCode base (omega N) t = sourceCode base common t := by
  induction N with
  | zero => rfl
  | succ N ih => exact ih

/-- a run fact changes no global. -/
theorem omega_machine (N : Nat) : machine base (omega N) = machine base common := by
  induction N with
  | zero => rfl
  | succ N ih => exact ih

/-- the families are in every signature over the base. -/
theorem families_in (r : Stages) : Families (load base r).sig := by
  have tables := (load_tables base r).1
  exact ⟨⟨by rw [tables]; rfl, by rw [tables]; rfl⟩, by rw [tables]; rfl, by rw [tables]; rfl⟩

/-- the test is a constant of every signature. -/
theorem defined_in (N : Nat) : Families.Defined (load base (omega N)).sig := by
  rw [Families.Defined, omega_load]; rfl

/-- the partial constant is a thunk in every signature. -/
theorem partial_typed (N : Nat) (Γ : Ctx) :
    Judge strict base (omega N) Γ (.typed nonstandard thunkType) := by
  refine .partialConst (d := ⟨1, thunkType, witness, body nonstandard⟩) ?_
  induction N with
  | zero => rfl
  | succ N ih => exact ih

/-- the partial number is a thunked number in every signature. -/
theorem infinite_typed (N : Nat) (Γ : Ctx) :
    Judge strict base (omega N) Γ (.typed infinite lazyType) :=
  Judge.app (partial_typed N Γ) (((families_in _).star_typed Γ).source rfl)

/-- the check at a number is a boolean in every signature. -/
theorem check_typed (N n : Nat) (Γ : Ctx) :
    Judge strict base (omega N) Γ (.typed (check n) boolType) := by
  have nat := families_in (omega N)
  have one : Judge strict base (omega N) Γ (.typed (.app true (.const 0) (numeral n)) testType) :=
    Judge.app ((nat.const_typed (defined_in N) Γ).source rfl) ((nat.numbers.numeral Γ n).source rfl)
  exact Judge.app one (infinite_typed N Γ)

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := .family (.family (.family (.family .empty rfl (bool_checked _)) rfl
    (Computation.checked _)) rfl (Examples.unit_checked _)) rfl (lazy_checked rfl)
  booleans := rfl
  tables := fun _ _ _ h => by cases h

/-- the code of a term of the signature is read in the families of the base. -/
theorem code_in_base (r : Stages) (t : Tm) : sourceCode base r t =
    eraseWith base.program.sig (runtimeName r) .openVars .term t :=
  eraseWith_families (load_tables base r).1 _ _ _

/-- the partial constant is well-formed after every signature which does not use its name. -/
theorem block_formed {r : Stages} (after : WellFormed strict base r) (fresh : Fresh base r 1) :
    WellFormed strict base (.partials block :: r) := by
  have nat₁ := families_in r
  have nat₂ := families_in (.partials block :: r)
  refine .partials after (by simp [block]) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [block, List.mem_singleton] at m <;> subst m
  · exact fresh
  · exact ⟨⟨0, (nat₁.thunk_form []).source rfl⟩, (Judg.lam (nat₁.unit_form []) (nat₁.lazy_form _)
      (nat₁.lz_typed _)).source rfl⟩
  · exact .lam ((nat₂.unit_form _).source rfl) ((nat₂.lazy_form _).source rfl)
      (.con (F := lazyFamily) (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩) nat₂.lazy
        rfl rfl .nil (.cons (.partialConst (d := ⟨1, thunkType, witness, body nonstandard⟩) rfl)
          .nil) ((nat₂.lazy_form _).source rfl))
  · exact ⟨⟨by simp [Erasable], by rw [code_in_base]; rfl⟩,
      ⟨by simp [Erasable], by rw [code_in_base]; rfl⟩⟩

/-- the test and the partial constant are well-formed. -/
theorem common_formed : WellFormed strict base common := by
  have nat := families_in []
  exact block_formed (.total (.base formed) ⟨rfl, rfl⟩ ⟨⟨0, (nat.fun_form []).source rfl⟩,
    (nat.body_typed []).source rfl⟩ ⟨by simp [Erasable, Tm.shift, Tm.rename], rfl⟩) ⟨rfl, rfl⟩

/-! ## the runs -/

/-- the code of a check. -/
def checkCode (n : Nat) : Expr :=
  .app (.app (.glob (totalName 0)) (natCode n)) (.app (.glob (.part 1)) (.con (tag 2 0 0) .nil))

/-- numerals have code and are erasable. -/
theorem numeral_code (r : Stages) (n : Nat) : Erasable (load base r).sig (numeral n) ∧
    sourceCode base r (numeral n) = some (natCode n) := by
  induction n with
  | zero =>
    have found := (families_in r).numbers.numbers
    refine ⟨by simp [numeral, Erasable], ?_⟩
    unfold sourceCode
    simp only [numeral, eraseWith, found, naturals, Option.bind_eq_bind, Option.bind_some,
      List.getElem?_cons_zero, List.map_nil]
    rfl
  | succ n ih =>
    have found := (families_in r).numbers.numbers
    refine ⟨by simp [numeral, Erasable, ih.1], ?_⟩
    have code := ih.2
    unfold sourceCode at code ⊢
    simp only [numeral, eraseWith, found, naturals, Option.bind_eq_bind, Option.bind_some,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil, Arg.kept, code]
    rfl

/-- the code of a check. -/
theorem check_code (N n : Nat) : sourceCode base (omega N) (check n) = some (checkCode n) := by
  rw [omega_code]
  have code := (numeral_code common n).2
  unfold sourceCode at code ⊢
  simp only [eraseWith, code]
  rfl

/-- the code of the constant test. -/
def alwaysCode : Expr := .lam (.con (tag 0 0 1) .nil)

/-- the code of the case, with the previous test under its binder. -/
def caseCode : Expr :=
  .case (.var 0) (.alt (tag 3 0 0) (.con (tag 0 0 0) .nil)
    (.alt (tag 3 0 1) (.app (.var 2) (.app (.var 0) (.con (tag 2 0 0) .nil))) .noalt))

/-- the code of the step of the recursion. -/
def stepCode : Expr := .lam (.lam (.lam caseCode))

/-- the compiled test. -/
theorem test_global : (machine base common).globals (totalName 0) = some (.lam
    (.app (.app (.app (.glob (recName 1 0)) alwaysCode) stepCode) (.var 0))) := rfl

/-- the compiled partial constant. -/
theorem partial_global : (machine base common).globals (.part 1) =
    some (.lam (.con (tag 3 0 1) (.pair (.glob (.part 1)) .nil))) := rfl

/-- the recursor of the numbers. -/
def recCode : Expr :=
  .lam (.lam (.lam (.case (.var 0) (.alt (tag 1 0 0) (.var 2) (.alt (tag 1 0 1)
    (.app (.app (.var 2) (.var 0)) (.app (.app (.app (.glob (recName 1 0)) (.var 3)) (.var 2))
      (.var 0))) .noalt)))))

/-- the compiled recursor of the numbers. -/
theorem rec_global : (machine base common).globals (recName 1 0) = some recCode := rfl

/-- the value of the test for a number, over the environment in which the methods are closed. -/
def testValue (ρ : Val) : Nat → Val
  | 0 => .clos ρ (.con (tag 0 0 1) .nil)
  | n + 1 => .clos (.pair (testValue ρ n) (.pair (natValue n) ρ)) caseCode

/-- the value of the partial thunk. -/
def thunkValue : Val := .clos .nil (.con (tag 3 0 1) (.pair (.glob (.part 1)) .nil))

/-- the value of the partial thunked number. -/
def lazyValue : Val := .con (tag 3 0 1) (.pair thunkValue .nil)

/-- a value of the environment is read at no cost. -/
abbrev Reads (env : Val) (e : Expr) (v : Val) : Prop := Eval (machine base common) env e 0 0 v

/-- the recursion on a number returns the value of its test. -/
theorem rec_runs (ρ : Val) (n : Nat) : ∀ {env : Val} {e₀ e₁ e : Expr},
    Reads env e₀ (.clos ρ (.con (tag 0 0 1) .nil)) → Reads env e₁ (.clos ρ (.lam (.lam caseCode))) →
    Reads env e (natValue n) → Eval (machine base common) env
      (.app (.app (.app (.glob (recName 1 0)) e₀) e₁) e) (7 * n + 5) 0 (testValue ρ n) := by
  have start : ∀ {env : Val} {e₀ e₁ : Expr} {v w : Val}, Reads env e₀ v → Reads env e₁ w →
      Eval (machine base common) env (.app (.app (.glob (recName 1 0)) e₀) e₁) 3 0
        (.clos (.pair w (.pair v .nil)) (.case (.var 0) (.alt (tag 1 0 0) (.var 2) (.alt (tag 1 0 1)
          (.app (.app (.var 2) (.var 0)) (.app (.app (.app (.glob (recName 1 0)) (.var 3)) (.var 2))
            (.var 0))) .noalt)))) :=
    fun d₀ d₁ => .app (s₁ := 2) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 0) (u₃ := 0)
      (.app (s₁ := 1) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 0) (u₃ := 0)
        (.glob (name := recName 1 0) (s := 0) (u := 0) rec_global .lam) d₀ .lam) d₁ .lam
  induction n with
  | zero =>
    intro env e₀ e₁ e d₀ d₁ d
    exact .app (s₁ := 3) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 0) (start d₀ d₁) d
      (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl (.var rfl))
  | succ n ih =>
    intro env e₀ e₁ e d₀ d₁ d
    have child := ih (env := .pair (natValue n) (.pair (natValue (n + 1))
      (.pair (.clos ρ (.lam (.lam caseCode))) (.pair (.clos ρ (.con (tag 0 0 1) .nil)) .nil))))
      (.var (index := 3) rfl) (.var (index := 2) rfl) (.var (index := 0) rfl)
    have out := Eval.app (s₁ := 3) (u₁ := 0) (s₂ := 0) (u₂ := 0) (start d₀ d₁) d
      (.caseCon (s₁ := 0) (u₁ := 0) (.var rfl) rfl
        (.app (s₁ := 1) (u₁ := 0) (s₃ := 0) (u₃ := 0)
          (.app (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 0) (u₃ := 0) (.var rfl) (.var rfl)
            .lam) child .lam))
    have steps : 3 + 0 + (0 + (1 + (7 * n + 5) + 0 + 1) + 1) + 1 = 7 * (n + 1) + 5 := by omega
    rw [steps] at out
    exact out

/-- the value of the partial thunk returns the partial thunked number, with one unfolding. -/
theorem force_runs {env : Val} {f : Expr} (d : Reads env f thunkValue) :
    Eval (machine base common) env (.app f (.con (tag 2 0 0) .nil)) 2 1 lazyValue :=
  .app (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 1) d (.con .nil)
    (.con (.pair (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0)
      (.glob (name := .part 1) (s := 0) (u := 0) partial_global .lam) .nil))

/-- the test for a number succeeds at the partial thunked number, with one unfolding for each
successor. -/
theorem value_runs (ρ : Val) (n : Nat) : ∀ {env : Val} {f a : Expr} {s s' u u' : Nat},
    Eval (machine base common) env f s u (testValue ρ n) →
    Eval (machine base common) env a s' u' lazyValue →
    Eval (machine base common) env (.app f a) (s + s' + 4 * n + 1) (u + u' + n) trueValue := by
  induction n with
  | zero =>
    intro env f a s s' u u' df da
    exact .app (s₃ := 0) (u₃ := 0) df da (.con .nil)
  | succ n ih =>
    intro env f a s s' u u' df da
    have inner := ih (env := .pair thunkValue (.pair lazyValue
      (.pair (testValue ρ n) (.pair (natValue n) ρ)))) (f := .var 2) (s := 0) (u := 0)
      (.var rfl) (force_runs (f := .var 0) (.var rfl))
    have out := Eval.app df da (.caseCon (s₁ := 0) (u₁ := 0) (.var rfl) rfl inner)
    have steps : s + s' + (0 + (0 + 2 + 4 * n + 1) + 1) + 1 = s + s' + 4 * (n + 1) + 1 := by omega
    have unfoldings : u + u' + (0 + (0 + 1 + n)) = u + u' + (n + 1) := by omega
    rw [steps, unfoldings] at out
    exact out

/-- **the check at a number succeeds**, in `11 (n + 1)` steps and `n + 2` partial unfoldings. -/
theorem check_runs (n : Nat) :
    Eval (machine base common) .nil (checkCode n) (cost n) (n + 2) trueValue := by
  have first := Eval.app (s₁ := 1) (u₁ := 0) (s₂ := 0) (u₂ := 0)
    (.glob (name := totalName 0) (s := 0) (u := 0) test_global .lam)
    (Tight.numeral_runs (machine base common) .nil n)
    (rec_runs (.pair (natValue n) .nil) n .lam .lam (.var rfl))
  have second : Eval (machine base common) .nil
      (.app (.glob (.part 1)) (.con (tag 2 0 0) .nil)) 3 2 lazyValue :=
    .app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 1)
      (.glob (name := .part 1) (s := 0) (u := 0) partial_global .lam) (.con .nil)
      (.con (.pair (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0)
        (.glob (name := .part 1) (s := 0) (u := 0) partial_global .lam) .nil))
  have out := value_runs _ n first second
  have steps : 1 + 0 + (7 * n + 5) + 1 + 3 + 4 * n + 1 = cost n := by unfold cost; omega
  have unfoldings : 0 + 0 + 0 + 2 + n = n + 2 := by omega
  rw [steps, unfoldings] at out
  exact out

/-- the recorded run of a check. -/
theorem check_succeeds (N n : Nat) :
    Succeeds strict base (omega N) (check n) (cost n) (cost n) (n + 2) :=
  ⟨checkCode n, check_code N n, by rw [omega_machine]; exact check_runs n, Nat.le_refl _⟩

/-- a check is closed. -/
theorem check_scoped (n : Nat) : (check n).Scoped 0 := by
  simp [Tm.Scoped, Tight.numeral_scoped]

/-- a check is erasable. -/
theorem check_erasable (r : Stages) (n : Nat) : Erasable (load base r).sig (check n) := by
  simp [Erasable, (numeral_code r n).1]

/-- **the signature with the facts for all numbers below a bound is well-formed.** -/
theorem omega_formed (N : Nat) : WellFormed strict base (omega N) := by
  induction N with
  | zero => exact common_formed
  | succ N ih =>
    exact .fact ih (check_typed N N []) (check_scoped N) (check_erasable _ N) (check_succeeds N N)

/-- the facts of a signature are the checks below the bound. -/
theorem omega_facts {N i budget : Nat} {earlier : Stages} {b : Tm}
    (f : HasFact (omega N) i earlier b budget) :
    ∃ n, n < N ∧ earlier = omega n ∧ b = check n ∧ budget = cost n := by
  induction N with
  | zero => cases f with | there f => cases f with | there f => cases f
  | succ N ih =>
    cases f with
    | here => exact ⟨N, by omega, rfl, rfl, rfl⟩
    | there f =>
      obtain ⟨n, small, out⟩ := ih f
      exact ⟨n, by omega, out⟩

/-- the number of the fact for a check. -/
theorem omega_fact {N n : Nat} (small : n < N) :
    HasFact (omega N) (omega n).length (omega n) (check n) (cost n) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases last : n = N
    · subst last; exact .here
    · exact .there (ih (by omega))

/-- **the run fact proves that the check is `True`.** -/
theorem has {N n : Nat} (small : n < N) (Γ : Ctx) : Judge strict base (omega N) Γ
    (.typed (.byRun (omega n).length) (.id boolType (check n) truth)) := by
  obtain ⟨e, code, run, le⟩ := check_succeeds n n
  exact .byRun (omega_fact small) (check_typed n n []) (check_scoped n) code run le

end LambdaP.Full.Stages.LazyNat
