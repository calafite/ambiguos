/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Expansion
import LambdaP.Stages.Simulate
import LambdaP.Stages.Observations
import LambdaP.Stages.Discriminate

/-!
# conservativity of run facts, and boolean adequacy

by induction on stages. at a run fact the prefix already has a presentation with auxiliary
globals. the recorded run is followed by a run of the translated boolean there. boolean adequacy
of the evaluator then gives the conversion of the translated boolean with `True`, so reflexivity
interprets the fact. the interpretation of the whole signature fixes the types of the base, and the
definitions of the target are eliminated.

the argument uses the evaluator only through two properties: the simulation at `True` and boolean
adequacy. so it is stated for any evaluator, and the evaluator of the paper is an instance.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {B : Base} {r : Stages}
  {aux : Nat → Nat → Nat} {k : Nat}

/-- **boolean adequacy** of an evaluator at a base: in every pure extension, a closed erasable
boolean whose erasure runs to `True` is convertible to `True`. -/
def BoolAdequate (run : Runtime → Expr → Nat → Nat → Val → Prop) (B : Base) : Prop :=
  ∀ {P : Program} {u : Tm} {e : Expr} {steps unfoldings : Nat}, Extension B P →
    Judg P.sig [] (.typed u boolType) → Erasable P.sig u → erase P.sig u = some e →
    run (P.machine B.tables) e steps unfoldings trueValue →
    Judg P.sig [] (.equal u truth boolType)

/-- **the simulation of an evaluator at `True`**: a run of source code with `u` partial unfoldings
is a run of the translated code over the presentation at every depth `k ≥ u`, with the same number
of steps. -/
def Simulates (run : Runtime → Expr → Nat → Nat → Val → Prop) (B : Base) : Prop :=
  ∀ {r : Stages} {aux : Nat → Nat → Nat} {k : Nat} {t : Tm} {e : Expr} {steps unfoldings : Nat},
    WellFormed (stratified run) B r → Presented run B aux k r → sourceCode B r t = some e →
    run (machine B r) e steps unfoldings trueValue → unfoldings ≤ k →
    ∃ n, run (presentedMachine B aux k r) (e.mapNames (placeName aux fun _ => k)) steps n trueValue

/-- the depth covers a recorded run of every run fact. -/
def Deep (run : Runtime → Expr → Nat → Nat → Val → Prop) (B : Base) (k : Nat) (r : Stages) :
    Prop :=
  ∀ {i earlier b budget}, HasFact r i earlier b budget → ∃ steps unfoldings,
    Succeeds (stratified run) B earlier b budget steps unfoldings ∧ unfoldings ≤ k

/-- a larger depth covers the same runs. -/
theorem Deep.mono {k' : Nat} (h : Deep run B k r) (le : k ≤ k') : Deep run B k' r := by
  intro i earlier b budget f
  obtain ⟨s, u, ok, small⟩ := h f
  exact ⟨s, u, ok, Nat.le_trans small le⟩

/-- a well-formed signature has finitely many run facts, so some depth covers them all. -/
theorem WellFormed.deep (h : WellFormed (stratified run) B r) : ∃ k, Deep run B k r := by
  induction h with
  | base => exact ⟨0, fun f => by cases f⟩
  | total _ _ _ _ ih | block _ _ _ ih | partials _ _ _ _ _ _ ih =>
    obtain ⟨k, deep⟩ := ih
    refine ⟨k, fun f => ?_⟩
    cases f with
    | there f => exact deep f
  | @fact r b budget steps unfoldings _ _ _ _ success ih =>
    obtain ⟨k, deep⟩ := ih
    refine ⟨max k unfoldings, fun f => ?_⟩
    cases f with
    | here => exact ⟨steps, unfoldings, success, Nat.le_max_right _ _⟩
    | there f => exact deep.mono (Nat.le_max_left _ _) f

/-- the translated boolean of a run fact is erasable and its code runs in the presentation. -/
theorem Presented.settle (h : Presented run B aux k r) (wf : WellFormed (stratified run) B r)
    (sim : Simulates run B) (adequate : BoolAdequate run B) {b : Tm} {e : Expr}
    {steps unfoldings : Nat} (typed : Judge (stratified run) B r [] (.typed b boolType))
    (ok : Erasable (load B r).sig b) (code : sourceCode B r b = some e)
    (success : run (machine B r) e steps unfoldings trueValue) (small : unfoldings ≤ k) :
    Judg (present B aux k r).sig [] (.equal (b.close (dagger aux k r)) truth boolType) := by
  have fam : (present B aux k r).sig.families = (load B r).sig.families :=
    h.defines.tables.1.trans (load_tables B r).1.symm
  obtain ⟨n, out⟩ := sim wf h code success small
  refine adequate h.extension (h.translates.judg typed) (ok.close (dagger_renames aux k r)
    (fun _ => by simp [dagger, Erasable]) fam) ?_ out
  rw [sourceCode_dagger fam, code]
  rfl

/-- **every run fact is settled**, by induction on stages: a fact uses the presentation of its
prefix, where the earlier facts are already interpreted. -/
theorem WellFormed.settled (wf : WellFormed (stratified run) B r) (names : Auxiliary B r aux)
    (sim : Simulates run B) (adequate : BoolAdequate run B) (deep : Deep run B k r) :
    Settled B aux k r := by
  induction wf with
  | base => intro _ _ _ _ no; cases no
  | total wf fresh check ok ih =>
    intro _ _ _ _ f
    cases f with
    | there f => exact ih (names.tail (.total wf fresh check ok)) (fun f => deep (.there f)) f
  | block wf here check ih =>
    intro _ _ _ _ f
    cases f with
    | there f => exact ih (names.tail (.block wf here check)) (fun f => deep (.there f)) f
  | partials wf nodup fresh check bodies ok ih =>
    intro _ _ _ _ f
    cases f with
    | there f =>
      exact ih (names.tail (.partials wf nodup fresh check bodies ok)) (fun f => deep (.there f)) f
  | @fact r b budget steps unfoldings wf typed cb ok success ih =>
    have names' := names.tail (.fact wf typed cb ok success)
    have earlier : Settled B aux k r := ih names' fun f => deep (.there f)
    intro _ _ _ _ f
    cases f with
    | there f => exact earlier f
    | here =>
      obtain ⟨s, u, ⟨e, code, runs, _⟩, small⟩ := deep .here
      exact (wf.presented names' earlier).settle wf sim adequate typed ok code runs small

/-- **the interpretation at a sufficient depth**, for any evaluator with the two properties: the
constants of every partial block become their unrollings at depth `k`, every run fact becomes
reflexivity, and typing and conversion are preserved. -/
theorem WellFormed.interpretation (wf : WellFormed (stratified run) B r) (sim : Simulates run B)
    (adequate : BoolAdequate run B) (deep : Deep run B k r) : Unrolled run B (fun _ => k) r := by
  obtain ⟨aux, names⟩ := wf.auxiliary
  exact wf.unrolled (wf.justified names (wf.settled names sim adequate deep))

/-- **conservativity from boolean adequacy**: the relative form of the theorem. -/
theorem WellFormed.conservative (wf : WellFormed (stratified run) B r) (sim : Simulates run B)
    (adequate : BoolAdequate run B) : Conservative (stratified run) B r := by
  obtain ⟨k, deep⟩ := wf.deep
  exact (wf.interpretation sim adequate deep).conservative wf

/-! ## the evaluator of the paper -/

/-- strict evaluation of closed code. -/
abbrev strictRun : Runtime → Expr → Nat → Nat → Val → Prop := fun R e s u v => Eval R .nil e s u v

/-- strict evaluation has the simulation property. -/
theorem strict_simulates (B : Base) : Simulates strictRun B := by
  intro r aux k t e steps unfoldings wf pre _ d small
  exact ⟨0, pre.simulation_ground wf d small (.con .nil)⟩

/-- the runtime tables of a formed base are restrictions of the kernel tables of every pure
extension, so its machine runs the extension. -/
theorem Base.Formed.runs (formed : B.Formed) {P : Program} (h : Extension B P) :
    P.Runs (P.machine B.tables) := by
  refine P.runs B.tables fun o p found v w entry => ?_
  obtain ⟨p', a, out, found', input, look, output⟩ := formed.tables o v w entry
  rw [h.defines.tables.2, found'] at found
  cases found
  exact ⟨a, out, input.extend h.defines.extends, look, output.extend h.defines.extends⟩

/-- **boolean adequacy of strict evaluation** from the theorem on the pure target. -/
theorem Base.Formed.boolAdequate (formed : B.Formed)
    (pure : ∀ P, Extension B P → PureTheorem P (P.machine B.tables)) :
    BoolAdequate strictRun B := by
  intro P u e steps unfoldings h typed ok code d
  have found : P.sig.families 0 = some boolFamily := by
    rw [h.defines.tables.1]; exact formed.booleans
  have thm := pure P h
  have out := thm.adequacy (formed.runs h) (boolObservation found) typed ok code d boolQuote
    (thm.kernel.boolDecoding found)
  have : boolQuote trueValue = truth := by simp [boolQuote]
  rwa [this] at out

/-- the theorem on the pure target holds for every pure extension of a covered base. -/
theorem Base.Formed.pureTheorem (formed : B.Formed) (cov : Covered B.program.sig) (P : Program)
    (h : Extension B P) : PureTheorem P (P.machine B.tables) :=
  (cov.define h.defines).pure (h.pure formed.pure) _

/-- the recorded run of a fact is its only run, so a bound on its unfoldings covers it. -/
theorem WellFormed.deep_of_bound (wf : WellFormed strict B r)
    (bound : ∀ {i earlier b budget steps unfoldings}, HasFact r i earlier b budget →
      Succeeds strict B earlier b budget steps unfoldings → unfoldings ≤ k) :
    Deep strictRun B k r := by
  have recorded : ∀ {r}, WellFormed strict B r → ∀ {i earlier b budget},
      HasFact r i earlier b budget →
      ∃ steps unfoldings, Succeeds strict B earlier b budget steps unfoldings := by
    intro r wf
    induction wf with
    | base => intro _ _ _ _ f; cases f
    | total _ _ _ _ ih | block _ _ _ ih | partials _ _ _ _ _ _ ih =>
      intro _ _ _ _ f
      cases f with
      | there f => exact ih f
    | fact _ _ _ _ success ih =>
      intro _ _ _ _ f
      cases f with
      | here => exact ⟨_, _, success⟩
      | there f => exact ih f
  intro i earlier b budget f
  obtain ⟨s, u, ok⟩ := recorded wf f
  exact ⟨s, u, ok, bound f ok⟩

/-- **conservativity and consistency.** let a finite well-formed signature be given over a base for
which the theorem on the pure target holds in every pure extension, and let `k` be at least the
number of partial unfoldings of the recorded run of every run fact. then the interpretation which
uses depth `k` in every partial block and sends every run fact to reflexivity at `True` preserves
typing and conversion. so the signature is conservative over its base and has no closed term of the
empty type. -/
theorem conservativity (wf : WellFormed strict B r)
    (pure : ∀ P, Extension B P → PureTheorem P (P.machine B.tables))
    (bound : ∀ {i earlier b budget steps unfoldings}, HasFact r i earlier b budget →
      Succeeds strict B earlier b budget steps unfoldings → unfoldings ≤ k) :
    DefinesOver B.program.sig (uniformTarget B k r).sig ∧
      (∀ {Γ J}, Judge strict B r Γ J →
        Judg (uniformTarget B k r).sig (closeCtx (uniform k r) Γ) (J.close (uniform k r))) ∧
      (∀ {p d}, opaques r p = some d → (uniform k r).name p = unrollAt k r p k) ∧
      (∀ i, (uniform k r).fact i = reflTrue) ∧
      Conservative strict B r ∧ ∀ t, ¬ Judge strict B r [] (.typed t .void) := by
  have adequate : BoolAdequate strictRun B := wf.formed.boolAdequate pure
  have u : Unrolled strictRun B (fun _ => k) r :=
    WellFormed.interpretation wf (strict_simulates B) adequate (wf.deep_of_bound bound)
  have cons : Conservative strict B r := u.conservative wf
  have kernel := (pure B.program .base).kernel
  exact ⟨u.defines, fun d => u.translates.judg d,
    fun found => uniform_name (by rw [found]; rfl), fun i => unrolling_fact _ _ i, cons,
    cons.consistent fun _ d => kernel.consistent d⟩

/-- **conservativity over a covered base**, with no premise besides the class of the base: tables on
literals or no tables, no indexed family, or every table declared before every indexed family. -/
theorem conservative (wf : WellFormed strict B r) (cov : Covered B.program.sig) :
    Conservative strict B r :=
  WellFormed.conservative wf (strict_simulates B) (wf.formed.boolAdequate
    (wf.formed.pureTheorem cov))

/-- **consistency over a covered base.** -/
theorem consistent (wf : WellFormed strict B r) (cov : Covered B.program.sig) (t : Tm) :
    ¬ Judge strict B r [] (.typed t .void) :=
  (conservative wf cov).consistent
    (fun _ d => (wf.formed.pureTheorem cov _ .base).kernel.consistent d) t

end LambdaP.Full.Stages
