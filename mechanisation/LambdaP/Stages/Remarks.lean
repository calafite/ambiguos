/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Equivalence
import LambdaP.Stages.Tight

/-!
# remarks next to the theorems

short facts which the paper states in its text or which an independent audit checked: with no stage
the source judgement is the pure one, the depth may be any bound on the budgets, every typed
interpretation which keeps the base gives conservativity, the equation of the unrolling holds for
every well-formed prefix, and a partial constant needs an inhabited type. the last section shows
that the methods of a structural block must be written as abstractions, which loses no function.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {K : Calculus} {B : Base} {r : Stages} {Γ : Ctx} {J : Form}

/-! ## the source judgement with no stage -/

/-- a pure signature which has the tables of `r`, where `r` has no partial constant and no fact. -/
structure Plain (K : Calculus) (B : Base) (r : Stages) (S : Signature) : Prop where
  families : ∀ {f F}, (load B r).sig.families f = some F → S.families f = some F
  primitives : ∀ {f F}, (load B r).sig.primitives f = some F → S.primitives f = some F
  definitions : ∀ {f F}, (load B r).sig.definitions f = some F → S.definitions f = some F
  operations : ∀ {g ks}, (load B r).sig.operations g = some ks → S.operations g = some ks
  noPartial : ∀ p, opaques r p = none
  noFact : ∀ {i e b n}, ¬ K.scope r i e b n

/-- a judgement which can use no partial constant and no run fact is a pure judgement. -/
theorem Plain.pure {S : Signature} (h : Plain K B r S) (d : Judge K B r Γ J) : Judg S Γ J := by
  induction d with
  | nil => exact .nil
  | cons _ _ a s => exact .cons (a h) (s h)
  | nilEq => exact .nilEq
  | consEq _ _ a s => exact .consEq (a h) (s h)
  | var v => exact .var v
  | sort => exact .sort
  | pi _ _ a b => exact .pi (a h) (b h)
  | lam _ _ _ a b c => exact .lam (a h) (b h) (c h)
  | app _ _ f a => exact .app (f h) (a h)
  | letE _ _ _ a b c => exact .letE (a h) (b h) (c h)
  | void => exact .void
  | abort _ _ a e => exact .abort (a h) (e h)
  | id _ _ _ a x y => exact .id (a h) (x h) (y h)
  | refl _ _ a x => exact .refl (a h) (x h)
  | jElim _ _ _ _ _ _ a x y q p d => exact .jElim (a h) (x h) (y h) (q h) (p h) (d h)
  | litTy => exact .litTy
  | lit => exact .lit
  | prim o _ _ a t => exact .prim (h.primitives o) (a h) (t h)
  | const g c b _ _ t d => exact .const (h.definitions g) c b (t h) (d h)
  | data f m _ _ valid _ small _ _ p ix pars types uses =>
    exact .data (h.families f) m (p h) (ix h) valid (fun x y z e => pars x y z e h) small
      (fun x y e => types x y e h) (fun x y z e => uses x y z e h)
  | con f m c _ _ _ p a t => exact .con (h.families f) m c (p h) (a h) (t h)
  | elim f m g _ _ _ _ _ p ms hs ix s =>
    exact .elim (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | split f m g _ _ _ _ _ p ms hs ix s =>
    exact .split (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | conv _ _ a b => exact .conv (a h) (b h)
  | reflexive _ a => exact .reflexive (a h)
  | symm _ a => exact .symm (a h)
  | trans _ _ a b => exact .trans (a h) (b h)
  | convEq _ _ a b => exact .convEq (a h) (b h)
  | piCong _ _ a b => exact .piCong (a h) (b h)
  | lamCong _ _ _ a b c => exact .lamCong (a h) (b h) (c h)
  | appCong _ _ f a => exact .appCong (f h) (a h)
  | letCong _ _ _ a b c => exact .letCong (a h) (b h) (c h)
  | abortCong _ _ a e => exact .abortCong (a h) (e h)
  | idCong _ _ _ a x y => exact .idCong (a h) (x h) (y h)
  | reflCong _ _ a x => exact .reflCong (a h) (x h)
  | jCong _ _ _ _ _ _ a x y q p d => exact .jCong (a h) (x h) (y h) (q h) (p h) (d h)
  | primCong o _ _ a t => exact .primCong (h.primitives o) (a h) (t h)
  | dataCong f m _ _ _ p ix t => exact .dataCong (h.families f) m (p h) (ix h) (t h)
  | conCong f m c _ _ _ p a t => exact .conCong (h.families f) m c (p h) (a h) (t h)
  | elimCong f m g _ _ _ _ _ p ms hs ix s =>
    exact .elimCong (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | splitCong f m g _ _ _ _ _ p ms hs ix s =>
    exact .splitCong (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | splitElim _ _ a b => exact .splitElim (a h) (b h)
  | call o fits _ a => exact .call (h.operations o) fits (a h)
  | callCong o fits fits' _ a => exact .callCong (h.operations o) fits fits' (a h)
  | callApps o fits _ a => exact .callApps (h.operations o) fits (a h)
  | beta _ _ _ _ a b c d => exact .beta (a h) (b h) (c h) (d h)
  | zeta _ _ _ a b c => exact .zeta (a h) (b h) (c h)
  | jRefl _ _ a b => exact .jRefl (a h) (b h)
  | litCaseBranch bs _ e _ a b => exact .litCaseBranch bs (a h) e (b h)
  | litCaseFallback bs _ e _ a b => exact .litCaseFallback bs (a h) e (b h)
  | primCompute o e c d s _ _ _ a t b =>
    exact .primCompute (h.primitives o) e c d s (a h) (t h) (b h)
  | unfold g c b _ _ t d => exact .unfold (h.definitions g) c b (t h) (d h)
  | iota f m c g p s _ _ a b => exact .iota (h.families f) m c g p s (a h) (b h)
  | litCase bs _ _ _ _ p b d s =>
    exact .litCase bs (p h) (fun v w e => b v w e h) (fun v e => d v e h) (s h)
  | litCaseCong bs bs' _ e _ _ _ p b d s =>
    exact .litCaseCong bs bs' (p h) e (fun v x y e e' => b v x y e e' h) (fun v e => d v e h) (s h)
  | partialConst found => rw [h.noPartial] at found; cases found
  | byRun scope => exact (h.noFact scope).elim

/-- **with no stage the source judgement is the pure judgement of the base.** -/
theorem base_exact : Judge strict B [] Γ J ↔ Judg B.program.sig Γ J :=
  ⟨Plain.pure ⟨id, id, id, id, fun _ => rfl, fun h => by cases h⟩, fun d => d.source rfl⟩

/-! ## later stages -/

/-- the second list of stages has every declaration and every fact of the first. -/
structure Grows (K : Calculus) (B : Base) (r r' : Stages) : Prop where
  families : ∀ {f F}, (load B r).sig.families f = some F → (load B r').sig.families f = some F
  primitives : ∀ {f F}, (load B r).sig.primitives f = some F →
    (load B r').sig.primitives f = some F
  definitions : ∀ {f F}, (load B r).sig.definitions f = some F →
    (load B r').sig.definitions f = some F
  operations : ∀ {g ks}, (load B r).sig.operations g = some ks →
    (load B r').sig.operations g = some ks
  partials : ∀ {p d}, opaques r p = some d → opaques r' p = some d
  facts : ∀ {i e b n}, K.scope r i e b n → K.scope r' i e b n

/-- a judgement holds in every list of stages with more declarations and facts. -/
theorem Judge.lift {r' : Stages} (h : Grows K B r r') (d : Judge K B r Γ J) : Judge K B r' Γ J := by
  induction d with
  | nil => exact .nil
  | cons _ _ a s => exact .cons (a h) (s h)
  | nilEq => exact .nilEq
  | consEq _ _ a s => exact .consEq (a h) (s h)
  | var v => exact .var v
  | sort => exact .sort
  | pi _ _ a b => exact .pi (a h) (b h)
  | lam _ _ _ a b c => exact .lam (a h) (b h) (c h)
  | app _ _ f a => exact .app (f h) (a h)
  | letE _ _ _ a b c => exact .letE (a h) (b h) (c h)
  | void => exact .void
  | abort _ _ a e => exact .abort (a h) (e h)
  | id _ _ _ a x y => exact .id (a h) (x h) (y h)
  | refl _ _ a x => exact .refl (a h) (x h)
  | jElim _ _ _ _ _ _ a x y q p d => exact .jElim (a h) (x h) (y h) (q h) (p h) (d h)
  | litTy => exact .litTy
  | lit => exact .lit
  | prim o _ _ a t => exact .prim (h.primitives o) (a h) (t h)
  | const g c b _ _ t d => exact .const (h.definitions g) c b (t h) (d h)
  | data f m _ _ valid _ small _ _ p ix pars types uses =>
    exact .data (h.families f) m (p h) (ix h) valid (fun x y z e => pars x y z e h) small
      (fun x y e => types x y e h) (fun x y z e => uses x y z e h)
  | con f m c _ _ _ p a t => exact .con (h.families f) m c (p h) (a h) (t h)
  | elim f m g _ _ _ _ _ p ms hs ix s =>
    exact .elim (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | split f m g _ _ _ _ _ p ms hs ix s =>
    exact .split (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | conv _ _ a b => exact .conv (a h) (b h)
  | reflexive _ a => exact .reflexive (a h)
  | symm _ a => exact .symm (a h)
  | trans _ _ a b => exact .trans (a h) (b h)
  | convEq _ _ a b => exact .convEq (a h) (b h)
  | piCong _ _ a b => exact .piCong (a h) (b h)
  | lamCong _ _ _ a b c => exact .lamCong (a h) (b h) (c h)
  | appCong _ _ f a => exact .appCong (f h) (a h)
  | letCong _ _ _ a b c => exact .letCong (a h) (b h) (c h)
  | abortCong _ _ a e => exact .abortCong (a h) (e h)
  | idCong _ _ _ a x y => exact .idCong (a h) (x h) (y h)
  | reflCong _ _ a x => exact .reflCong (a h) (x h)
  | jCong _ _ _ _ _ _ a x y q p d => exact .jCong (a h) (x h) (y h) (q h) (p h) (d h)
  | primCong o _ _ a t => exact .primCong (h.primitives o) (a h) (t h)
  | dataCong f m _ _ _ p ix t => exact .dataCong (h.families f) m (p h) (ix h) (t h)
  | conCong f m c _ _ _ p a t => exact .conCong (h.families f) m c (p h) (a h) (t h)
  | elimCong f m g _ _ _ _ _ p ms hs ix s =>
    exact .elimCong (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | splitCong f m g _ _ _ _ _ p ms hs ix s =>
    exact .splitCong (h.families f) m g (p h) (ms h) (hs h) (ix h) (s h)
  | splitElim _ _ a b => exact .splitElim (a h) (b h)
  | call o fits _ a => exact .call (h.operations o) fits (a h)
  | callCong o fits fits' _ a => exact .callCong (h.operations o) fits fits' (a h)
  | callApps o fits _ a => exact .callApps (h.operations o) fits (a h)
  | beta _ _ _ _ a b c d => exact .beta (a h) (b h) (c h) (d h)
  | zeta _ _ _ a b c => exact .zeta (a h) (b h) (c h)
  | jRefl _ _ a b => exact .jRefl (a h) (b h)
  | litCaseBranch bs _ e _ a b => exact .litCaseBranch bs (a h) e (b h)
  | litCaseFallback bs _ e _ a b => exact .litCaseFallback bs (a h) e (b h)
  | primCompute o e c d s _ _ _ a t b =>
    exact .primCompute (h.primitives o) e c d s (a h) (t h) (b h)
  | unfold g c b _ _ t d => exact .unfold (h.definitions g) c b (t h) (d h)
  | iota f m c g p s _ _ a b => exact .iota (h.families f) m c g p s (a h) (b h)
  | litCase bs _ _ _ _ p b d s =>
    exact .litCase bs (p h) (fun v w e => b v w e h) (fun v e => d v e h) (s h)
  | litCaseCong bs bs' _ e _ _ _ p b d s =>
    exact .litCaseCong bs bs' (p h) e (fun v x y e e' => b v x y e e' h) (fun v e => d v e h) (s h)
  | partialConst found => exact .partialConst (h.partials found)
  | byRun scope typed closed code runs small _ =>
    exact .byRun (h.facts scope) typed closed code runs small

/-- a well-formed stage keeps every declaration and every fact before it. -/
theorem WellFormed.grows {run} {st : Stage} (wf : WellFormed (stratified run) B (st :: r)) :
    Grows (stratified run) B r (st :: r) := by
  have tab := load_tables B r
  have tab' := load_tables B (st :: r)
  refine ⟨fun f => ?_, fun f => ?_, fun {g d} f => ?_, fun f => ?_, fun {p d} f => ?_,
    fun s => .there s⟩
  · rw [tab'.1, ← tab.1]; exact f
  · rw [tab'.2, ← tab.2]; exact f
  · cases wf with
    | total _ fresh =>
      show insertAt _ _ _ _ = _
      unfold insertAt
      split
      · rename_i e; subst e; rw [fresh.1] at f; cases f
      · exact f
    | @block _ Bl types F _ found check =>
      rw [load_block found]
      refine ((load B r).addBlock_old (B := Bl) (runtimeName r) types fun j M m e => ?_).1.trans f
      rw [e, (check j M m).1.1] at f; cases f
    | partials => exact f
    | fact => exact f
  · rw [load_operations B (st :: r), ← load_operations B r]; exact f
  · cases wf with
    | partials _ _ fresh =>
      simp only [opaques, fresh_member fresh (.inr (by rw [f]; rfl)), Option.none_or]; exact f
    | _ => exact f

/-- **a judgement holds after every later stage.** -/
theorem Judge.later {run} {st : Stage} (wf : WellFormed (stratified run) B (st :: r))
    (d : Judge (stratified run) B r Γ J) : Judge (stratified run) B (st :: r) Γ J :=
  d.lift wf.grows

/-! ## the depth and the interpretation -/

/-- a run unfolds at most as many partial constants as its budget, so a bound on the budgets is a
depth for the theorem. -/
theorem budgets_suffice {k : Nat}
    (big : ∀ {i earlier b n}, HasFact r i earlier b n → n ≤ k) :
    ∀ {i earlier b budget steps unfoldings}, HasFact r i earlier b budget →
      Succeeds strict B earlier b budget steps unfoldings → unfoldings ≤ k := by
  rintro i earlier b budget steps unfoldings f ⟨e, _, runs, small⟩
  exact Nat.le_trans (Eval.unfoldings_le runs) (Nat.le_trans small (big f))

/-- an interpretation which keeps the names of the base, in an extension of the base by definitions,
keeps the higher-order primitives. so the condition on them in a translation is no restriction on
the interpretations of the next theorem. -/
theorem operations_kept {T : Signature} {κ : Closing} (formed : B.Formed)
    (keep : κ.Keeps B.program.sig) (defs : DefinesOver B.program.sig T) {g : Nat} {ks : List Bool}
    (found : (load B r).sig.operations g = some ks) :
    T.operations g = some ks ∧ κ.name g = .const g := by
  rw [load_operations B r] at found
  exact ⟨defs.extends.operations found, keep g (formed.pure.ordered.called found)⟩

/-- **any typed interpretation which keeps the base gives conservativity.** -/
theorem any_interpretation {run} {T : Signature} {κ : Closing} (formed : B.Formed)
    (h : Translates (stratified run) B r T κ) (keep : κ.Keeps B.program.sig)
    (defs : DefinesOver B.program.sig T) : Conservative (stratified run) B r := by
  rintro A ⟨i, type⟩ ⟨t, d⟩
  have out := h.judg d
  simp only [Form.close] at out
  rw [show A.close κ = A from type.fixed keep] at out
  exact defs.conservative formed.pure.ordered ⟨i, type⟩ out

/-- **the equation of the unrolling holds for every well-formed prefix**: the two side conditions of
its general form are met by the interpretation of the prefix. -/
theorem unroll_succ_holds {run} {M : List Partial} {depth : Nat → Nat} {j p : Nat} {d : Partial}
    (wf : WellFormed (stratified run) B r) (just : Justified B depth r)
    (fresh : ∀ d ∈ M, Fresh B r d.name) (here : member M p = some d) :
    unroll (unrolling depth r) M (j + 1) p =
      (d.body.close ((unrolling depth r).extend M .const)).close
        (placeholders M (unroll (unrolling depth r) M j)) := by
  have un := wf.unrolled just
  have domain : ∀ g, ((target B depth r).sig.definitions g).isSome → Known B r g := by
    intro g some'
    refine .inl ?_
    cases e : (load B r).sig.definitions g with
    | some => rfl
    | none => rw [un.domain g e] at some'; cases some'
  have keeps : ∀ g, ((target B depth r).sig.definitions g).isSome →
      (placeholders M (unroll (unrolling depth r) M j)).name g = .const g := by
    intro g some'
    simp [placeholders, fresh_member fresh (domain g some')]
  refine unroll_succ here (fun g none => ?_) fun i => ?_
  · cases e : opaques r g with
    | none =>
      rw [unrolling_total e]
      simp [Fixed, Tm.close, placeholders, none]
    | some d' => exact (un.translates.partialConst e).fixed keeps
  · rw [unrolling_fact]; rfl

/-- **a partial constant needs an inhabited type**: no block has a member at the empty type,
    whatever
its witness and its body. -/
theorem no_void_partial {M : List Partial} {d : Partial} (mem : d ∈ M) (void : d.type = .void) :
    ¬ WellFormed strict B (.partials M :: r) := by
  intro wf
  cases wf with
  | partials prev _ _ check _ _ => exact consistent prev d.witness (void ▸ (check d mem).2)

/-! ## the methods of a structural block -/

namespace Method

open LambdaP.Full.Stages.Tight (natType zero succ motive base naturals_in)
open LambdaP.Full.Computation (naturals)

/-- the type of the step. -/
abbrev stepType : Tm := .pi true natType (.pi true boolType boolType)

/-- `fold g Zero = True`, `fold g (Succ n) = g n (fold g n)`, with the method given by `g` or by its
expansion. -/
def fold (m : Tm) : Block :=
  ⟨0, 1, [(true, stepType)], .nil, .cons motive .nil, .cons truth (.cons m .nil)⟩
/-- the method as a variable. -/
abbrev short : Tm := .var 0
/-- the method as an abstraction. -/
abbrev long : Tm :=
  .lam true natType (.lam true boolType (.app true (.app true (.var 2) (.var 1)) (.var 0)))
/-- the type of the block. -/
abbrev foldType : Tm := .pi true stepType (.pi true natType boolType)
/-- the kernel term of the block. -/
abbrev kernel (m : Tm) : Tm := .lam true stepType (.lam true natType
  (.elim 1 0 .nil (.cons motive .nil) (.cons truth (.cons m .nil)) .nil (.var 0)))

/-- the step has a type. -/
theorem step_form {S : Signature} (h : Tight.Naturals S) (Γ : Ctx) :
    Judg S Γ (.typed stepType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.type _) (.pi (i := 0) (j := 0) (h.bool _) (h.bool _))

/-- the kernel term is typed when its method is. -/
theorem kernel_typed {S : Signature} (h : Tight.Naturals S) {m : Tm}
    (dm : Judg S [natType, stepType] (.typed m stepType)) :
    Judg S [] (.typed (kernel m) foldType) := by
  refine .lam (step_form h _) (.pi (i := 0) (j := 0) (h.type _) (h.bool _)) (.lam (h.type _)
    (h.bool _) ?_)
  exact .conv (.elim (F := naturals) (l := 0) (motive := motive) h.numbers rfl rfl .nil
    (.cons (.lam (h.type _) .sort (h.bool _)) .nil)
    (.cons (.conv (boolRules h.booleans _).2.1 (.symm (h.at_motive (h.zero _))))
      (.cons (.conv dm (.piCong (.reflexive (h.type _)) (.piCong
        (.symm (h.at_motive (.var .here)))
        (.symm (h.at_motive (h.succ (.var (.there .here)))))))) .nil)) .nil (.var .here))
    (h.at_motive (.var .here))

/-- **a method given as a variable is refused**: the kernel term of the block is typed and erasable,
but the clause is read under the abstractions of the method. -/
theorem short_refused :
    (∀ M, naturals.members[0]? = some M → (fold short).kernel 0 M = kernel (.var 1)) ∧
      Checked strict base [] foldType (kernel (.var 1)) ∧
      Erasable (load base []).sig (kernel (.var 1)) ∧
      ¬ WellFormed strict base [.block (fold short) fun _ => foldType] := by
  have nat := naturals_in []
  refine ⟨fun M h => by cases h; rfl, ⟨⟨0, (Judg.pi (i := 0) (j := 0) (step_form nat [])
    (.pi (i := 0) (j := 0) (nat.type _) (nat.bool _))).source rfl⟩,
    (kernel_typed nat (.var (.there .here))).source rfl⟩,
    by simp [Erasable], fun wf => ?_⟩
  cases wf with
  | block _ found check =>
    cases found
    have code := (check 0 _ rfl).2.2.2
    exact absurd code (by decide)

/-- **its expansion is accepted**, so no function is lost. -/
theorem long_formed : WellFormed strict base [.block (fold long) fun _ => foldType] := by
  refine .block (F := naturals) (.base Tight.formed) rfl ?_
  intro j M h
  cases j with
  | succ j => cases j <;> cases h
  | zero =>
    cases h
    have nat := naturals_in []
    refine ⟨⟨rfl, rfl⟩, ⟨⟨0, (Judg.pi (i := 0) (j := 0) (step_form nat []) (.pi (i := 0) (j := 0)
      (nat.type _) (nat.bool _))).source rfl⟩, ?_⟩, ?_, rfl⟩
    · refine (kernel_typed (m := .lam true natType (.lam true boolType
        (.app true (.app true (.var 3) (.var 1)) (.var 0)))) nat ?_).source rfl
      exact .lam (nat.type _) (.pi (i := 0) (j := 0) (nat.bool _) (nat.bool _)) (.lam (nat.bool _)
        (nat.bool _) (.app (B := boolType) (.app (B := .pi true boolType boolType)
          (.var (.there (.there (.there .here)))) (.var (.there .here))) (.var .here)))
    · change Erasable _ (kernel (.lam true natType (.lam true boolType
        (.app true (.app true (.var 3) (.var 1)) (.var 0)))))
      simp [Erasable]

end Method

end LambdaP.Full.Stages
