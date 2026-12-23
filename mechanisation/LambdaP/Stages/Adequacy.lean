/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Conservativity

/-!
# adequacy for first-order observations

a closed source term of an observation type of the base runs to a ground value with `u` partial
unfoldings. then its interpretation at every depth `k ≥ u` is convertible to the decoding of the
value. the statement covers signatures with run facts, for depths which also cover their recorded
runs. without run facts there is no such condition, and the statement is the one of the paper.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {B : Base} {r : Stages} {aux : Nat → Nat → Nat} {k : Nat} {A t u : Tm}
  {quote : Val → Tm} {e : Expr} {steps unfoldings : Nat} {v : Val}

/-- **a decoded value of an extension is decoded in the base.** a term of an observation type of
the base, in a pure extension, runs only to retained trees of the base, so the decoding of its value
is a term of the base. otherwise the decoding could be changed at that value to a term which is not
closed, and the theorem on the pure target would type that term. -/
theorem quote_in_base {P : Program} (formed : B.Formed) (h : Extension B P)
    (thm : PureTheorem P (P.machine B.tables)) (obs : Observation B.program.sig A)
    (dec : Decoding B.program.sig A quote) (typed : Judg P.sig [] (.typed u A))
    (ok : Erasable P.sig u) (code : erase P.sig u = some e)
    (d : Eval (P.machine B.tables) .nil e steps unfoldings v) :
    Judg B.program.sig [] (.typed (quote v) A) ∧ Judg P.sig [] (.equal u (quote v) A) := by
  have sig := formed.pure.ordered
  let decoded : Prop := ∃ C, CtorTree B.program.sig none C ∧ Typed B.program.sig C A ∧
    retainedTree B.program.sig C = some v
  have obs' := obs.extend h.defines.extends
  have run := fun quote (dec : Decoding P.sig A quote) =>
    thm.adequacy (formed.runs h) obs' typed ok code d quote dec
  have mem : decoded := by
    refine Classical.byContradiction fun no => ?_
    let other : Val → Tm := fun w => if w = v then .var 0 else quote w
    have dec' : Decoding B.program.sig A other := by
      intro C w tree ty rt
      have ne : w ≠ v := fun e => no ⟨C, tree, ty, e ▸ rt⟩
      simp only [other, ite_eq_right ne]
      exact dec C w tree ty rt
    have out := run other (dec'.define sig h.defines obs.1)
    simp only [other, ite_true] at out
    have bad := (out.endpoints (h.pure formed.pure).ordered .nil).2.1.scoped
    exact absurd bad (Nat.not_lt_zero _)
  obtain ⟨C, tree, ty, rt⟩ := mem
  exact ⟨((dec C v tree ty rt).endpoints sig .nil).1, run quote (dec.define sig h.defines obs.1)⟩

/-- **adequacy for first-order observations, in the presentation and in the interpretation.** -/
theorem adequacy_both (wf : WellFormed strict B r)
    (pure : ∀ P, Extension B P → PureTheorem P (P.machine B.tables)) (names : Auxiliary B r aux)
    (deep : Deep strictRun B k r) (obs : Observation B.program.sig A)
    (dec : Decoding B.program.sig A quote) (typed : Judge strict B r [] (.typed t A))
    (ok : Erasable (load B r).sig t) (code : sourceCode B r t = some e)
    (d : Eval (machine B r) .nil e steps unfoldings v) (small : unfoldings ≤ k)
    (ground : Ground v) :
    Judg (present B aux k r).sig [] (.equal (t.close (dagger aux k r)) (quote v) A) ∧
      Judg (uniformTarget B k r).sig [] (.equal (t.close (uniform k r)) (quote v) A) := by
  have adequate : BoolAdequate strictRun B := wf.formed.boolAdequate pure
  have settled : Settled B aux k r :=
    WellFormed.settled wf names (strict_simulates B) adequate deep
  have pre : Presented strictRun B aux k r := WellFormed.presented wf names settled
  have just : Justified B (fun _ => k) r := WellFormed.justified (run := strictRun) wf names settled
  have un : Unrolled strictRun B (fun _ => k) r := WellFormed.unrolled wf just
  have fam : (present B aux k r).sig.families = (load B r).sig.families :=
    pre.defines.tables.1.trans (load_tables B r).1.symm
  obtain ⟨_, dA⟩ := obs.1
  have keep : (dagger aux k r).Keeps B.program.sig := fun g f => dagger_total (wf.base_known f).2
  have typed' := pre.translates.judg typed
  simp only [Form.close] at typed'
  rw [show A.close _ = A from dA.fixed keep] at typed'
  have code' : erase (present B aux k r).sig (t.close (dagger aux k r)) =
      some (e.mapNames (placeName aux fun _ => k)) := by
    rw [sourceCode_dagger fam, code]; rfl
  obtain ⟨base, out⟩ := quote_in_base wf.formed pre.extension (pure _ pre.extension) obs dec typed'
    (ok.close (dagger_renames aux k r) (fun _ => by simp [dagger, Erasable]) fam) code'
    (pre.simulation_ground wf d small ground)
  refine ⟨out, ?_⟩
  have ex := expand_expanding (B := B) (k := k) names
  have keep' : (expand aux k r).Keeps B.program.sig := fun g f =>
    ex.other g (.inl (wf.base_known f).1) (wf.base_known f).2
  have moved := (pre.expands names wf un just).pure out
  simp only [Form.close] at moved
  rwa [ex.close (typed.uses.mono (fun _ h => h) fun _ _ => trivial),
    show (quote v).close _ = _ from base.fixed keep', show A.close _ = A from dA.fixed keep']
    at moved

/-- **adequacy for first-order observations.** in a well-formed signature let `t` be a closed
erasable term of an observation type `A` of the base, and let its erasure run to a ground value
with `u` partial unfoldings. for every depth `k` which is at least `u` and covers the recorded runs
of the run facts, the interpretation of `t` at depth `k` is convertible to the decoding of the
value. -/
theorem adequacy (wf : WellFormed strict B r)
    (pure : ∀ P, Extension B P → PureTheorem P (P.machine B.tables))
    (deep : Deep strictRun B k r) (obs : Observation B.program.sig A)
    (dec : Decoding B.program.sig A quote) (typed : Judge strict B r [] (.typed t A))
    (ok : Erasable (load B r).sig t) (code : sourceCode B r t = some e)
    (d : Eval (machine B r) .nil e steps unfoldings v) (small : unfoldings ≤ k)
    (ground : Ground v) :
    Judg (uniformTarget B k r).sig [] (.equal (t.close (uniform k r)) (quote v) A) := by
  obtain ⟨aux, names⟩ := wf.auxiliary
  exact (adequacy_both wf pure names deep obs dec typed ok code d small ground).2

/-- **the statement of the paper**: a signature without run facts. every depth types the
interpretation, and every depth `k ≥ u` makes it convertible to the decoding of the value. -/
theorem adequacy_without_facts (wf : WellFormed strict B r) (none : NoFacts r)
    (pure : ∀ P, Extension B P → PureTheorem P (P.machine B.tables))
    (obs : Observation B.program.sig A) (dec : Decoding B.program.sig A quote)
    (typed : Judge strict B r [] (.typed t A)) (ok : Erasable (load B r).sig t)
    (code : sourceCode B r t = some e) (d : Eval (machine B r) .nil e steps unfoldings v)
    (ground : Ground v) :
    (∀ k, Judg (uniformTarget B k r).sig []
      (.typed (t.close (uniform k r)) (A.close (uniform k r)))) ∧
      ∀ k, unfoldings ≤ k →
        Judg (uniformTarget B k r).sig [] (.equal (t.close (uniform k r)) (quote v) A) :=
  ⟨fun k => (WellFormed.unrolled (run := strictRun) (depth := fun _ => k) wf
      none.justified).translates.judg typed,
    fun _ small => adequacy wf pure (fun f => (none f).elim) obs dec typed ok code d small ground⟩

/-- **a run refutes false equations.** let `a` be a term of the base, and let the base refute its
equality with the decoding of the value. then the signature proves no equality of `t` with `a`. -/
theorem adequacy_refutes (wf : WellFormed strict B r)
    (pure : ∀ P, Extension B P → PureTheorem P (P.machine B.tables))
    (obs : Observation B.program.sig A) (dec : Decoding B.program.sig A quote)
    (typed : Judge strict B r [] (.typed t A)) (ok : Erasable (load B r).sig t)
    (code : sourceCode B r t = some e) (d : Eval (machine B r) .nil e steps unfoldings v)
    (ground : Ground v) {a f : Tm} (pureTerm : Judg B.program.sig [] (.typed a A))
    (apart : Judg B.program.sig [] (.typed f (.pi true (.id A (quote v) a) .void))) (q : Tm) :
    ¬ Judge strict B r [] (.typed q (.id A t a)) := by
  intro dq
  obtain ⟨k, deep⟩ := WellFormed.deep (run := strictRun) wf
  have deep' : Deep strictRun B (max k unfoldings) r := deep.mono (Nat.le_max_left _ _)
  have adequate : BoolAdequate strictRun B := wf.formed.boolAdequate pure
  have un : Unrolled strictRun B (fun _ => max k unfoldings) r :=
    WellFormed.interpretation wf (strict_simulates B) adequate deep'
  have eq := adequacy wf pure deep' obs dec typed ok code d (Nat.le_max_right _ _) ground
  obtain ⟨_, dA⟩ := obs.1
  have keep := WellFormed.keeps wf fun _ => max k unfoldings
  have proof := un.translates.judg dq
  simp only [Form.close, Tm.close] at proof
  rw [show A.close _ = A from dA.fixed keep, show a.close _ = a from pureTerm.fixed keep] at proof
  have ext := un.defines.extends
  have absurd' := Judg.app (B := .void) (apart.extend ext) (.conv proof
    (.idCong (.reflexive (dA.extend ext)) eq (.reflexive (pureTerm.extend ext))))
  obtain ⟨w, dw⟩ := un.defines.conservative wf.formed.pure.ordered ⟨0, .void⟩ absurd'
  exact (pure _ .base).kernel.consistent dw

end LambdaP.Full.Stages
