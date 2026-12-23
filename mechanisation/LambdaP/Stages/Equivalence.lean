/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Conservativity

/-!
# conservativity and boolean adequacy are equivalent

for any evaluator which has the simulation property, boolean adequacy, conservativity of every
well-formed signature and consistency of every well-formed signature are equivalent. the kernel
claims of the pure target are a hypothesis here and do not mention the evaluator. the last
section gives the theorem without this hypothesis for the covered bases, and an evaluator which
fails boolean adequacy.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {K : Calculus} {B : Base} {r : Stages}

/-- a signature with total stages only: it presents a pure extension of the base. -/
structure Total (K : Calculus) (B : Base) (r : Stages) (P : Program) : Prop where
  formed : WellFormed K B r
  loads : load B r = P
  opaque_free : ∀ g, opaques r g = none
  code_free : ∀ p, partialCode B r p = none

/-- without partial constants the runtime names are the total names. -/
theorem Total.names {P : Program} (h : Total K B r P) : runtimeName r = totalName := by
  funext g
  simp only [runtimeName, h.opaque_free g, Option.isSome_none, Bool.false_eq_true, ite_false]

/-- the runtime environment of a total signature is the one of its program. -/
theorem Total.machine {P : Program} (h : Total K B r P) : machine B r = P.machine B.tables := by
  simp only [Stages.machine, Program.machine, h.loads]
  congr 1
  funext n
  cases n with
  | part p => exact h.code_free p
  | _ => rfl

/-- **every pure extension of a base is a well-formed signature** without partial constants and
run facts. -/
theorem Extension.staged {P : Program} (h : Extension B P) (formed : B.Formed) (K : Calculus) :
    ∃ r, Total K B r P := by
  induction h with
  | base => exact ⟨[], .base formed, rfl, fun _ => rfl, fun _ => rfl⟩
  | @total P g A t _ fresh check ok code ih =>
    obtain ⟨r, prev⟩ := ih
    have names := prev.names
    refine ⟨.total g A t :: r, .total prev.formed ⟨by rw [prev.loads]; exact fresh,
      prev.opaque_free g⟩ ?_ ?_, ?_, prev.opaque_free, prev.code_free⟩
    · obtain ⟨_, _, ⟨i, dA⟩, dt⟩ := check
      exact ⟨⟨i, dA.source (by rw [prev.loads])⟩, dt.source (by rw [prev.loads])⟩
    · unfold Runnable sourceCode
      rw [prev.loads, names]
      exact ⟨ok, code⟩
    · simp only [load, prev.loads, names]
  | @block P Bl F types _ check ih =>
    obtain ⟨r, prev⟩ := ih
    have names := prev.names
    have found : (load B r).sig.families Bl.family = some F := by rw [prev.loads]; exact check.1
    refine ⟨.block Bl types :: r, .block prev.formed found fun j M m => ?_, ?_, prev.opaque_free,
      prev.code_free⟩
    · obtain ⟨fresh, ⟨_, _, ⟨i, dA⟩, dt⟩, ok, code⟩ := check.2 j M m
      refine ⟨⟨by rw [prev.loads]; exact fresh, prev.opaque_free _⟩,
        ⟨⟨i, dA.source (by rw [prev.loads])⟩, dt.source (by rw [prev.loads])⟩, ?_, ?_⟩
      · rw [prev.loads]; exact ok
      · rw [prev.loads, names, runtimeWith_total]; exact code
    · rw [load_block found, prev.loads, names]

/-- **a wrong boolean run makes one run fact inconsistent.** let a closed boolean of a pure
extension run to `True`, and let the kernel not make it convertible to `True`. then the signature
with this single run fact is well-formed and has a closed term of the empty type. -/
theorem Extension.inconsistent {P : Program} (h : Extension B P) (formed : B.Formed)
    (kernel : PureKernel P.sig) {u : Tm} {e : Expr} {steps unfoldings : Nat}
    (typed : Judg P.sig [] (.typed u boolType)) (ok : Erasable P.sig u)
    (code : erase P.sig u = some e)
    (success : run (P.machine B.tables) e steps unfoldings trueValue)
    (no : ¬ Judg P.sig [] (.equal u truth boolType)) :
    ∃ r, WellFormed (stratified run) B r ∧
      ∃ t, Judge (stratified run) B r [] (.typed t .void) := by
  have found : P.sig.families 0 = some boolFamily := by
    rw [h.defines.tables.1]; exact formed.booleans
  obtain ⟨r, total⟩ := h.staged formed (stratified run)
  have code' : sourceCode B r u = some e := by
    unfold sourceCode
    rw [total.loads, total.names]
    exact code
  have success' : run (Stages.machine B r) e steps unfoldings trueValue := by
    rw [total.machine]; exact success
  have sig : (load B (.fact u steps :: r)).sig = P.sig := congrArg Program.sig total.loads
  have typed' : Judge (stratified run) B r [] (.typed u boolType) :=
    typed.source (by rw [total.loads])
  refine ⟨.fact u steps :: r, .fact total.formed typed' typed.scoped
    (by rw [total.loads]; exact ok) ⟨e, code', success', Nat.le_refl _⟩,
    .app true refute (.byRun r.length), ?_⟩
  have proof : Judge (stratified run) B (.fact u steps :: r) []
      (.typed (.byRun r.length) (.id boolType u truth)) :=
    .byRun .here typed' typed.scoped code' success' (Nat.le_refl _)
  have equal : Judg P.sig [] (.equal u falsity boolType) := by
    rcases kernel.bool found typed with r | r
    · exact r.2.2
    · exact (no r.2.2).elim
  obtain ⟨type, yes, _⟩ := boolRules found []
  have statement : Judg P.sig []
      (.equal (.id boolType u truth) (.id boolType falsity truth) (.sort 0)) :=
    .idCong (.reflexive type) equal (.reflexive yes)
  have out := Judge.app (K := stratified run) (B := B) ((refute_typed found).source sig.symm)
    (.conv proof (statement.source sig.symm))
  exact out

/-- **conservativity and boolean adequacy.** for an evaluator with the simulation property and a
base whose pure extensions have the kernel claims, the following are equivalent: boolean adequacy,
conservativity of every well-formed signature, and consistency of every well-formed signature. -/
theorem conservativity_iff (formed : B.Formed)
    (kernel : ∀ P, Extension B P → PureKernel P.sig) (sim : Simulates run B) :
    (BoolAdequate run B ↔
      ∀ r, WellFormed (stratified run) B r → Conservative (stratified run) B r) ∧
    ((∀ r, WellFormed (stratified run) B r → Conservative (stratified run) B r) ↔
      ∀ r, WellFormed (stratified run) B r →
        ∀ t, ¬ Judge (stratified run) B r [] (.typed t .void)) := by
  have one : BoolAdequate run B →
      ∀ r, WellFormed (stratified run) B r → Conservative (stratified run) B r :=
    fun adequate r wf => wf.conservative sim adequate
  have two : (∀ r, WellFormed (stratified run) B r → Conservative (stratified run) B r) →
      ∀ r, WellFormed (stratified run) B r →
        ∀ t, ¬ Judge (stratified run) B r [] (.typed t .void) :=
    fun cons r wf => (cons r wf).consistent fun _ d => (kernel _ .base).consistent d
  have three : (∀ r, WellFormed (stratified run) B r →
      ∀ t, ¬ Judge (stratified run) B r [] (.typed t .void)) → BoolAdequate run B := by
    intro sound P u e steps unfoldings h typed ok code success
    refine Classical.byContradiction fun no => ?_
    obtain ⟨r, wf, t, d⟩ := h.inconsistent formed (kernel P h) typed ok code success no
    exact sound r wf t d
  exact ⟨⟨one, fun cons => three (two cons)⟩, ⟨two, fun sound => one (three sound)⟩⟩

/-- **the equivalence over a covered base**, where the kernel claims are proved. -/
theorem covered_iff (formed : B.Formed) (cov : Covered B.program.sig) (sim : Simulates run B) :
    (BoolAdequate run B ↔
      ∀ r, WellFormed (stratified run) B r → Conservative (stratified run) B r) ∧
    ((∀ r, WellFormed (stratified run) B r → Conservative (stratified run) B r) ↔
      ∀ r, WellFormed (stratified run) B r →
        ∀ t, ¬ Judge (stratified run) B r [] (.typed t .void)) :=
  conservativity_iff formed (fun P h => (formed.pureTheorem cov P h).kernel) sim

/-! ## an evaluator which is not adequate -/

/-- the evaluator which answers `True` to every program. -/
def yesRun : Runtime → Expr → Nat → Nat → Val → Prop :=
  fun _ _ steps unfoldings v => steps = 0 ∧ unfoldings = 0 ∧ v = trueValue

/-- it has the simulation property. -/
theorem yes_simulates (B : Base) : Simulates yesRun B :=
  fun _ _ _ d _ => ⟨0, d.1, rfl, rfl⟩

/-- it is not adequate at the booleans, over any base with the kernel claims. -/
theorem yes_inadequate (formed : B.Formed) (kernel : PureKernel B.program.sig) :
    ¬ BoolAdequate yesRun B := by
  intro adequate
  obtain ⟨_, _, no⟩ := boolRules formed.booleans []
  have code : erase B.program.sig falsity = some (.con (tag 0 0 0) .nil) := by
    simp only [erase, eraseWith, formed.booleans, boolFamily]
    rfl
  have out := adequate .base no (by simp [Erasable]) code ⟨rfl, rfl, rfl⟩
  exact absurd (kernel.disjoint out) (by decide)

/-- **the equivalence is not vacuous**: with this evaluator some well-formed signature has a closed
term of the empty type. -/
theorem yes_inconsistent (formed : B.Formed) (cov : Covered B.program.sig) :
    ∃ r, WellFormed (stratified yesRun) B r ∧
      ∃ t, Judge (stratified yesRun) B r [] (.typed t .void) := by
  refine Classical.byContradiction fun none => ?_
  have iff := covered_iff formed cov (yes_simulates B)
  refine yes_inadequate formed (formed.pureTheorem cov _ .base).kernel
    (iff.1.mpr (iff.2.mpr fun r wf t d => none ⟨r, wf, t, d⟩))

end LambdaP.Full.Stages
