/-
author: Walter Linhares
created: 2026-12-24
modified: 2026-12-24
-/

import LambdaP.Stages.Omega

/-!
# the uniform statement is refuted

the union of the signatures of `LazyNat` proves, for every number, that the test succeeds at the
partial thunked number. the statement quantified over all numbers is false in it: a closed term
sends every proof of it to the empty type. so the facts are not the instances of one proof, and a
rule which passed from the closed instances to the quantified statement would be inconsistent.

the argument is internal. the rank of a thunked number is defined with the recursor, and by
induction every thunked number fails the test at the successor of its rank. the terms of this part
are typed in every pure signature with the four families and the test. the refutation applies them
to the partial constant. it uses no run fact.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

open LambdaP.Full.PlainExamples
open LambdaP.Full.Computation (naturals)
open LambdaP.Full.Stages.Tight (natType zero succ numeral Naturals)

variable {S : Signature} {Γ : Ctx}

/-! ## terms -/

/-- the type of the recursion hypothesis at a thunk, for a closed motive. -/
abbrev hypOver (P : Tm) : Tm := .pi true unitType (.app true P (.app true (.var 1) (.var 0)))

/-- the motive of the rank. -/
abbrev rankMotive : Tm := .lam true lazyType natType

/-- the methods of the rank: zero at `LZ`, and one more than the rank of the value of the thunk at
`LS`. -/
abbrev rankMethods : Tm :=
  .cons zero (.cons (.lam true thunkType (.lam true (hypOver rankMotive)
    (succ (.app true (.var 0) star)))) .nil)

/-- the number of successors of a thunked number, by recursion with a functional hypothesis. -/
abbrev rank (a : Tm) : Tm := .elim 3 0 .nil (.cons rankMotive .nil) rankMethods .nil a

/-- the test fails at the successor of the rank. -/
abbrev Fails (a : Tm) : Tm := .id boolType (test (succ (rank a)) a) falsity

/-- the motive of the induction. -/
abbrev failMotive : Tm := .lam true lazyType (Fails (.var 0))

/-- the methods of the induction: a defining equation, and the hypothesis at the unit value. -/
abbrev failMethods : Tm :=
  .cons (.refl boolType falsity) (.cons (.lam true thunkType (.lam true (hypOver failMotive)
    (.app true (.var 0) star))) .nil)

/-- the proof that a thunked number fails the test at the successor of its rank. -/
abbrev failure (a : Tm) : Tm := .elim 3 0 .nil (.cons failMotive .nil) failMethods .nil a

/-- the motive of a transport to equations with `True`. -/
abbrev toTruth (t : Tm) : Tm :=
  .lam true boolType (.lam true (.id boolType t.shift (.var 0)) (.id boolType (.var 1) truth))

/-- a proof of the empty type from proofs that one boolean is `True` and `False`. -/
abbrev clash (t yes no : Tm) : Tm :=
  .app true refute (.jElim boolType t (toTruth t) yes falsity no)

/-- **the uniform statement**: the test succeeds at a thunked number for every number. -/
abbrev Uniform (a : Tm) : Tm := .pi true natType (.id boolType (test (.var 0) a.shift) truth)

/-- the function which refutes the uniform statement at every thunked number. -/
abbrev bounded : Tm :=
  .lam true lazyType (.lam true (Uniform (.var 0))
    (clash (test (succ (rank (.var 1))) (.var 1)) (.app true (.var 0) (succ (rank (.var 1))))
      (failure (.var 1))))

/-! ## typing in the pure target -/

/-- a boolean which is both `True` and `False` gives a proof of the empty type. -/
theorem clash_typed (found : S.families 0 = some boolFamily) {t yes no : Tm}
    (dt : Judg S Γ (.typed t boolType)) (dy : Judg S Γ (.typed yes (.id boolType t truth)))
    (dn : Judg S Γ (.typed no (.id boolType t falsity))) :
    Judg S Γ (.typed (clash t yes no) .void) := by
  have rules := boolRules found
  have side : Judg S (boolType :: Γ) (.typed (.id boolType t.shift (.var 0)) (.sort 0)) :=
    .id (rules _).1 (dt.weaken _) (.var .here)
  have inner : Judg S (.id boolType t.shift (.var 0) :: boolType :: Γ)
      (.typed (.id boolType (.var 1) truth) (.sort 0)) :=
    .id (rules _).1 (.var (.there .here)) (rules _).2.1
  have motive : Judg S Γ (.typed (toTruth t) (.pi true boolType
      (.pi true (.id boolType t.shift (.var 0)) (.sort 0)))) :=
    .lam (rules _).1 (.pi (i := 0) (j := 1) side .sort) (.lam side .sort inner)
  have compute : ∀ {z q : Tm}, Judg S Γ (.typed z boolType) →
      Judg S Γ (.typed q (.id boolType t z)) →
      Judg S Γ (.equal (.app true (.app true (toTruth t) z) q) (.id boolType z truth)
        (.sort 0)) := by
    intro z q dz dq
    have first := Judg.beta (k := true) (rules Γ).1 (.pi (k := true) (i := 0) (j := 1) side .sort)
      (.lam side .sort inner) dz
    have inst : (Tm.lam true (.id boolType t.shift (.var 0)) (.id boolType (.var 1) truth)).inst z =
        .lam true (.id boolType t z) (.id boolType z.shift truth) := by
      simp only [Tm.inst, Tm.subst, Tm.shift_subst_cons, Tm.subst_var]
      rfl
    have instType : (Tm.pi true (.id boolType t.shift (.var 0)) (.sort 0)).inst z =
        .pi true (.id boolType t z) (.sort 0) := by
      simp only [Tm.inst, Tm.subst, Tm.shift_subst_cons, Tm.subst_var]
      rfl
    rw [inst, instType] at first
    have second := Judg.beta (k := true) (.id (rules Γ).1 dt dz) .sort
      (.id (rules _).1 (dz.weaken _) (rules _).2.1) dq
    have back : (Tm.id boolType z.shift truth).inst q = .id boolType z truth := by
      simp only [Tm.inst, Tm.subst, Tm.shift_subst_cons, Tm.subst_var]
    rw [back] at second
    exact .trans (.appCong (B := .sort 0) first (.reflexive dq)) second
  have base := Judg.conv dy (.symm (compute dt (.refl (rules _).1 dt)))
  have moved := Judg.conv (.jElim (rules Γ).1 dt (rules _).2.2 dn motive base)
    (compute (rules _).2.2 dn)
  exact .app (B := .void) (refute_typed found) moved

/-- the successor respects equal numbers. -/
theorem _root_.LambdaP.Full.Stages.Tight.Naturals.succ_equal (h : Naturals S) {t u : Tm}
    (d : Judg S Γ (.equal t u natType)) : Judg S Γ (.equal (succ t) (succ u) natType) :=
  .conCong (F := naturals) (C := ⟨[.recursive true [] 0 .nil], .nil⟩) h.numbers rfl rfl .nilEq
    (.consEq d .nilEq) (h.type Γ)

/-- the hypothesis at a thunk under one more binder. -/
theorem hyp_shift (g : Tm) :
    (Tm.pi true unitType (.app true rankMotive (.app true g.shift (.var 0)))).shift =
      .pi true unitType (.app true rankMotive (.app true g.shift.shift (.var 0))) := by
  change Tm.pi true unitType (.app true rankMotive (.app true (g.shift.rename (Ren.up Nat.succ))
    (.var 0))) = _
  rw [Tm.shift_rename]

namespace Families

/-- the motive of the rank is a function into the universe. -/
theorem rank_motive (h : Families S) (Γ : Ctx) :
    Judg S Γ (.typed rankMotive (.pi true lazyType (.sort 0))) :=
  .lam (h.lazy_form _) .sort (h.numbers.type _)

/-- the motive of the rank is the type of numbers. -/
theorem at_rank (h : Families S) {a : Tm} (d : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.equal (.app true rankMotive a) natType (.sort 0)) :=
  .beta (B := .sort 0) (h.lazy_form _) .sort (h.numbers.type _) d

/-- the hypothesis of the rank is a type at every thunk. -/
theorem rank_hyp (h : Families S) {g : Tm} (d : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.typed (.pi true unitType (.app true rankMotive (.app true g.shift (.var 0))))
      (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.unit_form _) (.app (B := .sort 0) (h.rank_motive _)
    (.app (B := lazyType) (d.weaken _) (.var .here)))

/-- the rank of the value of the thunk, from the hypothesis. -/
theorem rank_child (h : Families S) {g e : Tm} (dg : Judg S Γ (.typed g thunkType))
    (de : Judg S Γ (.typed e (.pi true unitType (.app true rankMotive
      (.app true g.shift (.var 0)))))) : Judg S Γ (.typed (.app true e star) natType) := by
  have out := Judg.app de (h.star_typed _)
  have inst : (Tm.app true rankMotive (.app true g.shift (.var 0))).inst star =
      .app true rankMotive (.app true g star) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_cons, Tm.subst_var]
    rfl
  rw [inst] at out
  exact .conv out (h.at_rank (h.force_typed dg))

/-- the method of the rank at `LS`, under the binder of the thunk. -/
theorem rank_inner (h : Families S) (Γ : Ctx) : Judg S (thunkType :: Γ) (.typed
    (.lam true (hypOver rankMotive) (succ (.app true (.var 0) star)))
    (.pi true (hypOver rankMotive) natType)) :=
  .lam (h.rank_hyp (g := .var 0) (.var .here)) (h.numbers.type _)
    (h.numbers.succ (h.rank_child (g := .var 1) (.var (.there .here)) (.var .here)))

/-- the type of the method of the rank under the binder of the thunk. -/
theorem rank_result (h : Families S) (Γ : Ctx) : Judg S (thunkType :: Γ)
    (.typed (.pi true (hypOver rankMotive) natType) (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.rank_hyp (g := .var 0) (.var .here)) (h.numbers.type _)

/-- **the rank is a number.** -/
theorem rank_typed (h : Families S) {a : Tm} (da : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.typed (rank a) natType) := by
  have step : Judg S Γ (.typed (.lam true thunkType (.lam true (hypOver rankMotive)
      (succ (.app true (.var 0) star)))) (.pi true thunkType (.pi true (hypOver rankMotive)
        (.app true rankMotive (ls (.var 1)))))) :=
    .conv (.lam (h.thunk_form _) (h.rank_result _) (h.rank_inner _))
      (.piCong (.reflexive (h.thunk_form _)) (.piCong
        (.reflexive (h.rank_hyp (g := .var 0) (.var .here)))
        (.symm (h.at_rank (h.ls_typed (.var (.there .here)))))))
  exact .conv (.elim (F := lazyFamily) (l := 0) (motive := rankMotive) h.lazy rfl rfl .nil
    (.cons (h.rank_motive _) .nil) (.cons (.conv (h.numbers.zero _)
      (.symm (h.at_rank (h.lz_typed _)))) (.cons step .nil)) .nil da) (h.at_rank da)

/-- **the rank of `LZ` is zero.** -/
theorem rank_lz (h : Families S) (Γ : Ctx) : Judg S Γ (.equal (rank lz) zero natType) :=
  .iota (F := lazyFamily) (C := ⟨[], .nil⟩) (method := zero) h.lazy rfl rfl rfl trivial trivial
    (h.rank_typed (h.lz_typed _)) (h.numbers.zero _)

/-- **the rank of `LS` is one more than the rank of the value of the thunk.** -/
theorem rank_ls (h : Families S) {g : Tm} (dg : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.equal (rank (ls g)) (succ (rank (.app true g star))) natType) := by
  have value : Judg S (unitType :: Γ) (.typed (.app true g.shift (.var 0)) lazyType) :=
    .app (B := lazyType) (dg.weaken _) (.var .here)
  have hyp : Judg S Γ (.typed (.lam true unitType (rank (.app true g.shift (.var 0))))
      (.pi true unitType natType)) :=
    .lam (h.unit_form _) (h.numbers.type _) (h.rank_typed value)
  have hyp' : Judg S Γ (.typed (.lam true unitType (rank (.app true g.shift (.var 0))))
      (.pi true unitType (.app true rankMotive (.app true g.shift (.var 0))))) :=
    .conv hyp (.piCong (.reflexive (h.unit_form _)) (.symm (h.at_rank value)))
  have first := Judg.beta (k := true) (h.thunk_form _) (h.rank_result _) (h.rank_inner _) dg
  have given := Judg.var (Sg := S)
    (Lookup.here (A := .pi true unitType (.app true rankMotive (.app true g.shift (.var 0))))
      (Γ := Γ))
  rw [hyp_shift] at given
  have second := Judg.beta (k := true) (B := natType) (h.rank_hyp dg) (h.numbers.type _)
    (h.numbers.succ (h.rank_child (dg.weaken _) given)) hyp'
  have third := Judg.beta (k := true) (B := natType) (h.unit_form Γ) (h.numbers.type _)
    (h.rank_typed value) (h.star_typed _)
  have inst : (rank (.app true g.shift (.var 0))).inst star = rank (.app true g star) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_cons, Tm.subst_var]
    rfl
  rw [inst] at third
  have applied : Judg S Γ (.typed (.app true (.app true (.lam true thunkType
      (.lam true (hypOver rankMotive) (succ (.app true (.var 0) star)))) g)
        (.lam true unitType (rank (.app true g.shift (.var 0))))) natType) :=
    .app (B := natType) (.app (B := .pi true (hypOver rankMotive) natType)
      (.lam (h.thunk_form _) (h.rank_result _) (h.rank_inner _)) dg) hyp'
  have step := Judg.iota (F := lazyFamily) (p := .nil) (a := .cons g .nil)
    (C := ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩) h.lazy rfl rfl rfl trivial trivial
    (h.rank_typed (h.ls_typed dg)) applied
  exact .trans step (.trans (.appCong (B := natType) first (.reflexive hyp'))
    (.trans second (h.numbers.succ_equal third)))

/-- the failure at a thunked number is a type. -/
theorem fails_form (h : Families S) (found : Defined S) {a : Tm}
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.typed (Fails a) (.sort 0)) :=
  .id (h.bool_form _) (h.test_typed found (h.numbers.succ (h.rank_typed da)) da)
    (boolRules h.numbers.booleans _).2.2

/-- the motive of the induction is a function into the universe. -/
theorem fail_motive (h : Families S) (found : Defined S) (Γ : Ctx) :
    Judg S Γ (.typed failMotive (.pi true lazyType (.sort 0))) :=
  .lam (h.lazy_form _) .sort (h.fails_form found (.var .here))

/-- the motive of the induction is the failure. -/
theorem at_fail (h : Families S) (found : Defined S) {a : Tm} (d : Judg S Γ (.typed a lazyType)) :
    Judg S Γ (.equal (.app true failMotive a) (Fails a) (.sort 0)) :=
  .beta (B := .sort 0) (h.lazy_form _) .sort (h.fails_form found (.var .here)) d

/-- the hypothesis of the induction is a type. -/
theorem fail_hyp (h : Families S) (found : Defined S) (Γ : Ctx) :
    Judg S (thunkType :: Γ) (.typed (hypOver failMotive) (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.unit_form _) (.app (B := .sort 0) (h.fail_motive found _)
    (.app (B := lazyType) (.var (.there .here)) (.var .here)))

/-- **the test at the successor of the rank steps under `LS`.** -/
theorem fail_step (h : Families S) (found : Defined S) {g : Tm}
    (dg : Judg S Γ (.typed g thunkType)) :
    Judg S Γ (.equal (Fails (.app true g star)) (Fails (ls g)) (.sort 0)) := by
  have value := h.force_typed dg
  have whole := h.ls_typed dg
  have same : Judg S Γ (.equal (test (succ (rank (ls g))) (ls g))
      (test (succ (succ (rank (.app true g star)))) (ls g)) boolType) :=
    .appCong (B := boolType) (.appCong (B := testType) (.reflexive (h.const_typed found _))
      (h.numbers.succ_equal (h.rank_ls dg))) (.reflexive whole)
  exact .idCong (.reflexive (h.bool_form _)) (.symm (.trans same
    (h.test_ls found (h.numbers.succ (h.rank_typed value)) dg)))
    (.reflexive (boolRules h.numbers.booleans _).2.2)

/-- **every thunked number fails the test at the successor of its rank.** at `LZ` this is an
equation of the test. at `LS` it is the hypothesis at the unit value. -/
theorem failure_typed (h : Families S) (found : Defined S) {a : Tm}
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.typed (failure a) (Fails a)) := by
  have no := (boolRules h.numbers.booleans Γ).2.2
  have first : Judg S Γ (.typed (.refl boolType falsity) (.app true failMotive lz)) :=
    .conv (.refl (h.bool_form _) no) (.trans (.idCong (.reflexive (h.bool_form _))
      (.symm (h.test_lz found (h.rank_typed (h.lz_typed _)))) (.reflexive no))
      (.symm (h.at_fail found (h.lz_typed _))))
  have thunk : Judg S (hypOver failMotive :: thunkType :: Γ) (.typed (.var 1) thunkType) :=
    .var (.there .here)
  have result : Judg S (hypOver failMotive :: thunkType :: Γ)
      (.typed (.app true failMotive (ls (.var 1))) (.sort 0)) :=
    .app (B := .sort 0) (h.fail_motive found _) (h.ls_typed thunk)
  have child : Judg S (hypOver failMotive :: thunkType :: Γ)
      (.typed (.app true (.var 0) star) (.app true failMotive (.app true (.var 1) star))) :=
    .app (B := .app true failMotive (.app true (.var 2) (.var 0))) (.var .here) (h.star_typed _)
  have body : Judg S (hypOver failMotive :: thunkType :: Γ)
      (.typed (.app true (.var 0) star) (.app true failMotive (ls (.var 1)))) :=
    .conv child (.trans (h.at_fail found (h.force_typed thunk)) (.trans (h.fail_step found thunk)
      (.symm (h.at_fail found (h.ls_typed thunk)))))
  have second : Judg S Γ (.typed (.lam true thunkType (.lam true (hypOver failMotive)
      (.app true (.var 0) star))) (.pi true thunkType (.pi true (hypOver failMotive)
        (.app true failMotive (ls (.var 1)))))) :=
    .lam (h.thunk_form _) (.pi (h.fail_hyp found _) result) (.lam (h.fail_hyp found _) result body)
  exact .conv (.elim (F := lazyFamily) (l := 0) (motive := failMotive) h.lazy rfl rfl .nil
    (.cons (h.fail_motive found _) .nil) (.cons first (.cons second .nil)) .nil da)
    (h.at_fail found da)

/-- the uniform statement is a type at every thunked number. -/
theorem uniform_form (h : Families S) (found : Defined S) {a : Tm}
    (da : Judg S Γ (.typed a lazyType)) : Judg S Γ (.typed (Uniform a) (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.numbers.type _) (.id (h.bool_form _)
    (h.test_typed found (.var .here) (da.weaken _)) (boolRules h.numbers.booleans _).2.1)

/-- **no thunked number passes the test at every number**, as a closed term of the pure target. -/
theorem bounded_typed (h : Families S) (found : Defined S) (Γ : Ctx) :
    Judg S Γ (.typed bounded (.pi true lazyType (.pi true (Uniform (.var 0)) .void))) := by
  have value : Judg S (Uniform (.var 0) :: lazyType :: Γ) (.typed (.var 1) lazyType) :=
    .var (.there .here)
  have next := h.numbers.succ (h.rank_typed value)
  have yes : Judg S (Uniform (.var 0) :: lazyType :: Γ)
      (.typed (.app true (.var 0) (succ (rank (.var 1))))
        (.id boolType (test (succ (rank (.var 1))) (.var 1)) truth)) :=
    .app (B := .id boolType (test (.var 0) (.var 2)) truth) (.var .here) next
  have form := h.uniform_form (Γ := lazyType :: Γ) found (.var .here)
  exact .lam (h.lazy_form _) (.pi form .void) (.lam form .void
    (clash_typed h.numbers.booleans (h.test_typed found next value) yes
      (h.failure_typed found value)))

end Families

/-! ## the refutation in the source calculus -/

/-- **the uniform statement for the partial thunked number**: the test succeeds at every number. -/
abbrev uniform : Tm := Uniform infinite

/-- the refutation of the uniform statement. -/
abbrev notUniform : Tm := .app true bounded infinite

/-- the instance of the uniform statement at a number is the statement of its run fact. -/
theorem uniform_at (n : Nat) :
    (Tm.id boolType (test (.var 0) infinite.shift) truth).inst (numeral n) =
      .id boolType (check n) truth := rfl

/-- the uniform statement is a closed type. -/
theorem uniform_typed (N : Nat) (Γ : Ctx) :
    Judge strict base (omega N) Γ (.typed uniform (.sort 0)) := by
  have nat := families_in (omega N)
  have one : Judge strict base (omega N) (natType :: Γ)
      (.typed (.app true (.const 0) (.var 0)) testType) :=
    Judge.app ((nat.const_typed (defined_in N) _).source rfl) (.var .here)
  have holds : Judge strict base (omega N) (natType :: Γ)
      (.typed (test (.var 0) infinite) boolType) := Judge.app one (infinite_typed N _)
  exact .pi (i := 0) (j := 0) ((nat.numbers.type _).source rfl)
    (.id ((nat.bool_form _).source rfl) holds ((boolRules nat.numbers.booleans _).2.1.source rfl))

/-- **the signature with the partial constant and without a run fact refutes the uniform
statement.** -/
theorem common_refutes (Γ : Ctx) :
    Judge strict base common Γ (.typed notUniform (.pi true uniform .void)) :=
  Judge.app (((families_in common).bounded_typed (defined_in 0) Γ).source rfl) (infinite_typed 0 Γ)

/-- **the union proves the negation of the uniform statement.** -/
theorem union_refutes (Γ : Ctx) : Union Γ (.typed notUniform (.pi true uniform .void)) :=
  ⟨0, common_refutes Γ⟩

/-- **the uniform statement is not provable over the union.** -/
theorem union_not_uniform (t : Tm) : ¬ Union [] (.typed t uniform) := by
  intro d
  obtain ⟨N, dt, dn⟩ := d.both (union_refutes [])
  have void : Judge strict base (omega N) [] (.typed (.app true notUniform t) .void) :=
    Judge.app dn dt
  exact consistent (omega_formed N) _ void

/-- **the union proves every numeral instance and the negation of the universal closure.** so a rule
which gives the quantified statement from its closed instances makes the union inconsistent. -/
theorem instances_not_uniform :
    (∀ n, ∃ t, Union [] (.typed t (.id boolType (check n) truth))) ∧
      (∃ t, Union [] (.typed t (.pi true uniform .void))) ∧
      ¬ ∃ t, Union [] (.typed t uniform) :=
  ⟨fun n => ⟨_, union_has n []⟩, ⟨_, union_refutes []⟩, fun ⟨t, d⟩ => union_not_uniform t d⟩

end LambdaP.Full.Stages.LazyNat
