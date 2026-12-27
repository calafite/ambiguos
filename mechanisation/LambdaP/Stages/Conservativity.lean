/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-27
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
    (fun _ => by simp [dagger, Vector.dagger, Erasable]) fam) ?_ out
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

/-- **the theorem on the pure target holds for every pure extension of a formed base.** -/
theorem Base.Formed.pureTheorem (formed : B.Formed) (P : Program) (h : Extension B P) :
    PureTheorem P (P.machine B.tables) :=
  (h.pure formed.pure).pureTheorem _

/-- **boolean adequacy of strict evaluation** from the theorem on the pure target. -/
theorem Base.Formed.boolAdequate (formed : B.Formed) : BoolAdequate strictRun B := by
  intro P u e steps unfoldings h typed ok code d
  have found : P.sig.families 0 = some boolFamily := by
    rw [h.defines.tables.1]; exact formed.booleans
  have thm := formed.pureTheorem P h
  have out := thm.adequacy (formed.runs h) (boolObservation found) typed ok code d boolQuote
    (thm.kernel.boolDecoding found)
  have : boolQuote trueValue = truth := by simp [boolQuote]
  rwa [this] at out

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

/-- every recorded fact has a run within the per-block depth bounds. -/
def DeepBlocks (B : Base) (β level : Nat → Nat) (r : Stages) : Prop :=
  ∀ {i earlier b budget}, HasFact r i earlier b budget →
    ∃ steps counts e, sourceCode B earlier b = some e ∧
      BlockCounted (machine B earlier) β .nil e steps counts trueValue ∧
      steps ≤ budget ∧ ∀ block, counts block ≤ level block

/-- a uniform bound on total unfoldings bounds every block. -/
theorem Deep.blockDepths {B : Base} {r : Stages} {k : Nat} (deep : Deep strictRun B k r)
    (β : Nat → Nat) : DeepBlocks B β (fun _ => k) r := by
  intro i earlier b budget fact
  obtain ⟨steps, unfoldings, ⟨e, code, run, within⟩, small⟩ := deep fact
  obtain ⟨counts, counted, bounded⟩ := run.blockCounted β
  exact ⟨steps, counts, e, code, counted, within, fun block => Nat.le_trans (bounded block) small⟩

/-- a sufficiently deep run settles its boolean in a fixed-numbering presentation. -/
theorem Vector.Presented.settleBlocks {B : Base} {r : Stages} {β level : Nat → Nat}
    {aux : Nat → Nat → Nat} (h : Vector.Presented strictRun B aux level β r)
    (wf : WellFormed strict B r) {b : Tm} {e : Expr} {steps : Nat} {counts : Nat → Nat}
    (typed : Judge strict B r [] (.typed b boolType)) (ok : Erasable (load B r).sig b)
    (code : sourceCode B r b = some e)
    (run : BlockCounted (machine B r) β .nil e steps counts trueValue)
    (deep : ∀ block, counts block ≤ level block) :
    Judg (Vector.present B aux level β r).sig []
      (.equal (b.close (Vector.dagger aux level β r)) truth boolType) := by
  have fam : (Vector.present B aux level β r).sig.families = (load B r).sig.families :=
    h.defines.tables.1.trans (load_tables B r).1.symm
  apply wf.formed.boolAdequate h.extension (h.translates.judg typed)
    (ok.close (Vector.dagger_renames aux level β r) (fun _ => by simp [Vector.dagger, Erasable]) fam)
  · rw [Vector.sourceCode_dagger fam, code]
    rfl
  · exact h.simulation_ground wf run deep (.con .nil)

/-- all recorded facts settle in the presentation of their own prefixes. -/
theorem Vector.WellFormed.settledBlocks {B : Base} {r : Stages} {β level : Nat → Nat}
    {aux : Nat → Nat → Nat} (wf : WellFormed strict B r) (names : Auxiliary B r aux)
    (numbered : Vector.Numbered β r) (deep : DeepBlocks B β level r) :
    Vector.Settled B aux level β r := by
  induction wf with
  | base => intro _ _ _ _ no; cases no
  | total wf fresh check ok ih =>
    intro _ _ _ _ f
    cases f with
    | there f =>
      exact ih (names.tail (.total wf fresh check ok))
        (numbered.tail (.total wf fresh check ok)) (fun f => deep (.there f)) f
  | block wf here check ih =>
    intro _ _ _ _ f
    cases f with
    | there f =>
      exact ih (names.tail (.block wf here check))
        (numbered.tail (.block wf here check)) (fun f => deep (.there f)) f
  | partials wf nodup fresh check bodies ok ih =>
    intro _ _ _ _ f
    cases f with
    | there f =>
      exact ih (names.tail (.partials wf nodup fresh check bodies ok))
        (numbered.tail (.partials wf nodup fresh check bodies ok)) (fun f => deep (.there f)) f
  | @fact r b budget steps unfoldings wf typed cb ok success ih =>
    have names' := names.tail (.fact wf typed cb ok success)
    have numbers := numbered.tail (.fact wf typed cb ok success)
    have earlier : Vector.Settled B aux level β r := ih names' numbers fun f => deep (.there f)
    intro _ _ _ _ f
    cases f with
    | there f => exact earlier f
    | here =>
      obtain ⟨s, counts, e, code, run, _, bound⟩ := deep .here
      exact (Vector.WellFormed.presented wf names' numbers earlier).settleBlocks wf typed ok code run bound

/-- every bounded assignment gives a typing-preserving unrolling. -/
theorem WellFormed.interpretationBlocks {B : Base} {r : Stages} {β level : Nat → Nat}
    (wf : WellFormed strict B r) (numbered : Vector.Numbered β r) (deep : DeepBlocks B β level r) :
    Unrolled strictRun B (fun n => level (n + 1)) r := by
  obtain ⟨aux, names⟩ := wf.auxiliary
  have settled : Vector.Settled B aux level β r :=
    Vector.WellFormed.settledBlocks wf names numbered deep
  exact wf.unrolled (Vector.WellFormed.justified wf names numbered settled)

/-- block-specific unfolding bounds suffice for conservativity and consistency. -/
theorem conservativity_of_block_depths {B : Base} {r : Stages} {level : Nat → Nat}
    (wf : WellFormed strict B r) (deep : DeepBlocks B (blockOf r) level r) :
    DefinesOver B.program.sig (target B (fun n => level (n + 1)) r).sig ∧
      (∀ {Γ J}, Judge strict B r Γ J →
        Judg (target B (fun n => level (n + 1)) r).sig
          (closeCtx (unrolling (fun n => level (n + 1)) r) Γ)
          (J.close (unrolling (fun n => level (n + 1)) r))) ∧
      (∀ {p d}, opaques r p = some d →
        (unrolling (fun n => level (n + 1)) r).name p =
          Vector.unrollAt level r p (level (blockOf r p))) ∧
      (∀ i, (unrolling (fun n => level (n + 1)) r).fact i = reflTrue) ∧
      Conservative strict B r ∧ ∀ t, ¬ Judge strict B r [] (.typed t .void) := by
  have un := wf.interpretationBlocks (β := blockOf r) (fun _ _ => rfl) deep
  have cons : Conservative strict B r := un.conservative wf
  have kernel := (wf.formed.pureTheorem B.program .base).kernel
  exact ⟨un.defines, fun d => un.translates.judg d,
    fun found => Vector.uniform_name wf (fun _ _ => rfl) (by rw [found]; rfl),
    fun i => unrolling_fact _ _ i, cons, cons.consistent fun _ d => kernel.consistent d⟩


/-- **conservativity and consistency.** let `k` be at least the number of partial unfoldings of
the recorded run of every run fact of a finite well-formed signature. then the interpretation which
uses depth `k` in every partial block and sends every run fact to reflexivity at `True` preserves
typing and conversion. so the signature is conservative over its base and has no closed term of the
empty type. -/
theorem conservativity (wf : WellFormed strict B r)
    (bound : ∀ {i earlier b budget steps unfoldings}, HasFact r i earlier b budget →
      Succeeds strict B earlier b budget steps unfoldings → unfoldings ≤ k) :
    DefinesOver B.program.sig (uniformTarget B k r).sig ∧
      (∀ {Γ J}, Judge strict B r Γ J →
        Judg (uniformTarget B k r).sig (closeCtx (uniform k r) Γ) (J.close (uniform k r))) ∧
      (∀ {p d}, opaques r p = some d → (uniform k r).name p = unrollAt k r p k) ∧
      (∀ i, (uniform k r).fact i = reflTrue) ∧
      Conservative strict B r ∧ ∀ t, ¬ Judge strict B r [] (.typed t .void) := by
  have deep : Deep strictRun B k r := wf.deep_of_bound bound
  exact conservativity_of_block_depths wf (deep.blockDepths (blockOf r))

/-- **conservativity**: every finite well-formed signature is conservative over its base. -/
theorem conservative (wf : WellFormed strict B r) : Conservative strict B r :=
  WellFormed.conservative wf (strict_simulates B) wf.formed.boolAdequate

/-- **consistency**: no finite well-formed signature has a closed term of the empty type. -/
theorem consistent (wf : WellFormed strict B r) (t : Tm) :
    ¬ Judge strict B r [] (.typed t .void) :=
  (conservative wf).consistent
    (fun _ d => (wf.formed.pureTheorem _ .base).kernel.consistent d) t

end LambdaP.Full.Stages