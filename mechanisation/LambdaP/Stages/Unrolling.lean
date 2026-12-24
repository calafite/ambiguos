/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Blocks

/-!
# finite unrolling

a partial block is unrolled to a finite depth. depth zero is the witness, and depth `j + 1` is the
body with every constant of the block replaced by its unrolling at depth `j`. the interpretation of
the prefix is held fixed. the depth of each block is a parameter, chosen by the number of its stage.

the lemma on typing says that every unrolling has the translated type, whatever the depth, and that
the interpretation of the signature preserves typing and conversion. a signature with run facts
needs one more fact at each of them: the translated boolean is convertible to `True` in the
translated prefix (`Justified`). the lemma on witnesses is the case of depth zero without run facts.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {K : Calculus} {B : Base} {r : Stages}
  {T T' : Signature} {κ : Closing} {M : List Partial} {depth : Nat → Nat}

/-- the calculus of the paper with any evaluator. a run fact is checked in its prefix. -/
def stratified (run : Runtime → Expr → Nat → Nat → Val → Prop) : Calculus := ⟨run, HasFact⟩

/-- replaces the constants of one block and keeps the interpretation of the other names. -/
def _root_.LambdaP.Full.Closing.extend (κ : Closing) (M : List Partial) (u : Nat → Tm) : Closing :=
  ⟨fun g => if (member M g).isSome then u g else κ.name g, κ.fact⟩

/-- **the unrolling of a constant**, simultaneously within its block and over a fixed
interpretation of the prefix. -/
def unroll (κ : Closing) (M : List Partial) : Nat → Nat → Tm
  | 0, p => ((member M p).map fun d => d.witness.close κ).getD (κ.name p)
  | j + 1, p =>
    ((member M p).map fun d => d.body.close (κ.extend M (unroll κ M j))).getD (κ.name p)

/-- the proof term which stands for every run fact. -/
abbrev reflTrue : Tm := .refl boolType truth

/-- **the interpretation of a signature**, a partial block at the depth chosen for its stage. total
constants keep their names and every run fact becomes reflexivity. -/
def unrolling (depth : Nat → Nat) : Stages → Closing
  | [] => ⟨.const, fun _ => reflTrue⟩
  | .partials M :: r => (unrolling depth r).extend M (unroll (unrolling depth r) M (depth r.length))
  | _ :: r => unrolling depth r

/-- **the pure target of the interpretation**: the base and the translated total declarations. -/
def target (B : Base) (depth : Nat → Nat) : Stages → Program
  | [] => B.program
  | .total g A t :: r =>
    (target B depth r).addTotal totalName g (A.close (unrolling depth r))
      (t.close (unrolling depth r))
  | .block Bl types :: r =>
    match (load B r).sig.families Bl.family with
    | some F => (target B depth r).addBlock totalName (Bl.close (unrolling depth r)) F
        fun j => (types j).close (unrolling depth r)
    | none => target B depth r
  | .partials _ :: r => target B depth r
  | .fact _ _ :: r => target B depth r

/-- a constant found in a block is a member with that name. -/
theorem member_mem {p : Nat} {d : Partial} (h : member M p = some d) : d ∈ M ∧ d.name = p :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- the families and primitives of a signature are those of its base. -/
theorem load_tables (B : Base) (r : Stages) :
    (load B r).sig.families = B.program.sig.families ∧
      (load B r).sig.primitives = B.program.sig.primitives := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons st r ih =>
    cases st with
    | total | partials | fact => exact ih
    | block Bl types =>
      simp only [load]
      split
      · obtain ⟨a, b⟩ := (load B r).addBlock_tables (runtimeName r) Bl _ types
        exact ⟨a.trans ih.1, b.trans ih.2⟩
      · exact ih

/-- the higher-order primitives of a signature are those of its base. -/
theorem load_operations (B : Base) (r : Stages) :
    (load B r).sig.operations = B.program.sig.operations := by
  induction r with
  | nil => rfl
  | cons st r ih =>
    cases st with
    | total | partials | fact => exact ih
    | block Bl types =>
      simp only [load]
      split
      · exact ((load B r).addBlock_operations (runtimeName r) Bl _ types).trans ih
      · exact ih

/-- a structural block over a known family. -/
theorem load_block {Bl : Block} {types : Nat → Tm} {F : Family}
    (found : (load B r).sig.families Bl.family = some F) :
    load B (.block Bl types :: r) = (load B r).addBlock (runtimeName r) Bl F types := by
  simp only [load, found]

/-- the target of a structural block over a known family. -/
theorem target_block {Bl : Block} {types : Nat → Tm} {F : Family}
    (found : (load B r).sig.families Bl.family = some F) :
    target B depth (.block Bl types :: r) =
      (target B depth r).addBlock totalName (Bl.close (unrolling depth r)) F
        fun j => (types j).close (unrolling depth r) := by
  simp only [target, found]

/-- a constant which is not partial keeps its name. -/
theorem unrolling_total {g : Nat} (h : opaques r g = none) :
    (unrolling depth r).name g = .const g := by
  induction r with
  | nil => rfl
  | cons st r ih =>
    cases st with
    | total | block | fact => exact ih h
    | partials M =>
      simp only [opaques, Option.or_eq_none_iff] at h
      simp only [unrolling, Closing.extend, h.1, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact ih h.2

/-- every run fact becomes reflexivity. -/
theorem unrolling_fact (depth : Nat → Nat) (r : Stages) (i : Nat) :
    (unrolling depth r).fact i = reflTrue := by
  induction r with
  | nil => rfl
  | cons st r ih => cases st <;> exact ih

/-- the names used by the declarations of a signature are known in it. -/
structure Closed (B : Base) (r : Stages) : Prop where
  definitions : ∀ {g A t}, (load B r).sig.definitions g = some (A, t) →
    A.Uses (Known B r) (fun _ => True) ∧ t.Uses (Known B r) fun _ => True
  partials : ∀ {p d}, opaques r p = some d → d.type.Uses (Known B r) fun _ => True
  facts : ∀ {i earlier b budget}, HasFact r i earlier b budget →
    b.Uses (Known B r) fun _ => True

/-- a stage forgets no name. -/
theorem WellFormed.known_cons {st : Stage} (h : WellFormed K B (st :: r)) {g : Nat}
    (known : Known B r g) : Known B (st :: r) g := by
  cases h with
  | total =>
    refine known.imp (fun h => ?_) id
    show (insertAt _ _ _ _).isSome = true
    unfold insertAt
    split
    · rfl
    · exact h
  | @block _ Bl types F _ found _ =>
    refine known.imp (fun h => ?_) id
    rw [load_block found]
    rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨_, same⟩
    · rw [((load B r).addBlock_new (runtimeName r) Bl types m).1]; rfl
    · rw [same]; exact h
  | partials =>
    refine known.imp id fun h => ?_
    simp only [opaques, Option.isSome_or, h, Bool.or_true]
  | fact => exact known

/-- **a well-formed signature mentions only its own names.** -/
theorem WellFormed.closed (h : WellFormed K B r) : Closed B r := by
  have uses : ∀ {r r' : Stages} {Γ t A}, (∀ g, Known B r g → Known B r' g) →
      Judge K B r Γ (.typed t A) → t.Uses (Known B r') fun _ => True :=
    fun sub d => d.uses.mono sub fun _ _ => trivial
  have widen : ∀ {st : Stage} {r : Stages}, WellFormed K B (st :: r) →
      Closed B r → (∀ {g A t}, (load B r).sig.definitions g = some (A, t) →
        A.Uses (Known B (st :: r)) (fun _ => True) ∧ t.Uses (Known B (st :: r)) fun _ => True) ∧
      (∀ {p d}, opaques r p = some d → d.type.Uses (Known B (st :: r)) fun _ => True) ∧
      ∀ {i earlier b budget}, HasFact r i earlier b budget →
        b.Uses (Known B (st :: r)) fun _ => True :=
    fun wf c =>
      have sub := fun g (known : Known B _ g) => wf.known_cons known
      ⟨fun f => ⟨(c.definitions f).1.mono sub fun _ _ => trivial,
        (c.definitions f).2.mono sub fun _ _ => trivial⟩,
        fun f => (c.partials f).mono sub fun _ _ => trivial,
        fun f => (c.facts f).mono sub fun _ _ => trivial⟩
  induction h with
  | base formed =>
    refine ⟨fun found => ?_, fun found => (by cases found), fun found => (by cases found)⟩
    obtain ⟨_, _, ⟨_, dA⟩, dt⟩ := formed.pure.ordered.definition found
    exact ⟨dA.uses.mono (fun _ h => .inl h) fun _ no => no.elim,
      dt.uses.mono (fun _ h => .inl h) fun _ no => no.elim⟩
  | @total r g A t wf fresh check ok ih =>
    have whole := WellFormed.total wf fresh check ok
    have sub := fun g (known : Known B r g) => whole.known_cons known
    obtain ⟨old, op, fa⟩ := widen whole ih
    refine ⟨fun found => ?_, op, fun f => ?_⟩
    · change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · cases found
        exact ⟨uses sub check.1.choose_spec, uses sub check.2⟩
      · exact old found
    · cases f with
      | there f => exact fa f
  | @block r Bl types F wf found check ih =>
    have whole := WellFormed.block wf found check
    have sub := fun g (known : Known B r g) => whole.known_cons known
    obtain ⟨old, op, fa⟩ := widen whole ih
    refine ⟨fun {g A t} here => ?_, op, fun f => ?_⟩
    · rw [load_block found] at here
      rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
        ⟨j, M, m, rfl⟩ | ⟨_, same⟩
      · rw [((load B r).addBlock_new (runtimeName r) Bl types m).1] at here
        cases here
        obtain ⟨_, ⟨dA, dt⟩, _⟩ := check j M m
        exact ⟨uses sub dA.choose_spec, uses sub dt⟩
      · rw [same] at here
        exact old here
    · cases f with
      | there f => exact fa f
  | @partials r M wf nodup fresh check bodies ok ih =>
    have whole := WellFormed.partials wf nodup fresh check bodies ok
    have sub := fun g (known : Known B r g) => whole.known_cons known
    obtain ⟨old, op, fa⟩ := widen whole ih
    refine ⟨old, fun {p d} found => ?_, fun f => ?_⟩
    · simp only [opaques, Option.or_eq_some_iff] at found
      rcases found with h | ⟨_, h⟩
      · exact uses sub (check d (member_mem h).1).1.choose_spec
      · exact op h
    · cases f with
      | there f => exact fa f
  | @fact r b budget _ _ _ typed _ _ _ ih =>
    refine ⟨ih.definitions, ih.partials, fun f => ?_⟩
    cases f with
    | here => exact typed.uses.mono (fun _ h => h) fun _ _ => trivial
    | there f => exact ih.facts f

/-- the families and primitives of a formed base are left alone by a closing which keeps its
definitions. -/
theorem Base.Formed.fixed (formed : B.Formed) (keep : κ.Keeps B.program.sig)
    (ext : Extends B.program.sig T) :
    (∀ {f F}, (load B r).sig.families f = some F → T.families f = some F ∧ F.Fixed κ) ∧
      ∀ {o p}, (load B r).sig.primitives o = some p →
        T.primitives o = some p ∧ p.Fixed κ := by
  rw [(load_tables B r).1, (load_tables B r).2]
  exact ⟨fun found => ⟨ext.families found, (formed.pure.ordered.checked.family found).fixed keep⟩,
    fun found => ⟨ext.primitives found, (formed.pure.ordered.primitive found).fixed keep⟩⟩

/-- the base of a well-formed signature is formed. -/
theorem WellFormed.formed (h : WellFormed K B r) : B.Formed := by
  induction h with
  | base f => exact f
  | _ => assumption

/-- a definition of the base is a definition of every signature over it. -/
theorem WellFormed.base_known (h : WellFormed K B r) {g : Nat}
    (found : (B.program.sig.definitions g).isSome) :
    ((load B r).sig.definitions g).isSome ∧ opaques r g = none := by
  induction h with
  | base => exact ⟨found, rfl⟩
  | total _ _ _ _ ih =>
    refine ⟨?_, ih.2⟩
    show (insertAt _ _ _ _).isSome = true
    unfold insertAt
    split
    · rfl
    · exact ih.1
  | @block r Bl types F _ fam _ ih =>
    refine ⟨?_, ih.2⟩
    rw [load_block fam]
    rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨_, same⟩
    · rw [((load B r).addBlock_new (runtimeName r) Bl types m).1]; rfl
    · rw [same]; exact ih.1
  | @partials r M _ _ fresh _ _ _ ih =>
    refine ⟨ih.1, ?_⟩
    simp only [opaques, ih.2, Option.or_none]
    cases e : member M g with
    | none => rfl
    | some d =>
      obtain ⟨m, rfl⟩ := member_mem e
      have := (fresh d m).1
      rw [this] at ih
      cases ih.1
  | fact _ _ _ _ _ ih => exact ih

/-- a translation into a signature is a translation into every extension. -/
theorem Translates.extend (h : Translates K B r T κ) (ext : Extends T T') :
    Translates K B r T' κ where
  closed := h.closed
  families found := ⟨ext.families (h.families found).1, (h.families found).2⟩
  primitives found := ⟨ext.primitives (h.primitives found).1, (h.primitives found).2⟩
  operations found := ⟨ext.operations (h.operations found).1, (h.operations found).2⟩
  total found := ⟨(h.total found).1.extend ext, (h.total found).2.extend ext⟩
  partialConst found := (h.partialConst found).extend ext
  runFact scope := (h.runFact scope).extend ext

/-- the names of a new block are not known in its prefix. -/
theorem fresh_member (fresh : ∀ d ∈ M, Fresh B r d.name) {g : Nat} (known : Known B r g) :
    member M g = none := by
  cases e : member M g with
  | none => rfl
  | some d =>
    obtain ⟨m, rfl⟩ := member_mem e
    obtain ⟨a, b⟩ := fresh d m
    unfold Known at known
    rw [a, b] at known
    simp at known

/-- replacing the constants of a new block does not change a term of the prefix. -/
theorem extend_agrees (fresh : ∀ d ∈ M, Fresh B r d.name) (u : Nat → Tm) {t : Tm}
    (uses : t.Uses (Known B r) fun _ => True) : t.close (κ.extend M u) = t.close κ := by
  refine Tm.close_congr uses (fun g known => ?_) fun _ _ => rfl
  simp only [Closing.extend, fresh_member fresh known, Option.isSome_none, Bool.false_eq_true,
    ite_false]

/-- **a well-typed prefix interpretation extends over a partial block** by any closed terms of the
translated types. -/
theorem Translates.block (h : Translates (stratified run) B r T κ) (formed : B.Formed)
    (closed : Closed B r) (keep : κ.Keeps B.program.sig)
    (known : ∀ g, (B.program.sig.definitions g).isSome → Known B r g)
    (ext : Extends B.program.sig T) (fresh : ∀ d ∈ M, Fresh B r d.name) (u : Nat → Tm)
    (shut : ∀ p d, member M p = some d → (u p).Scoped 0)
    (types : ∀ d ∈ M, d.type.Uses (Known B r) fun _ => True)
    (typed : ∀ p d, member M p = some d → Judg T [] (.typed (u p) (d.type.close κ))) :
    Translates (stratified run) B (.partials M :: r) T (κ.extend M u) := by
  have keep' : (κ.extend M u).Keeps B.program.sig := by
    intro g found
    simp only [Closing.extend, fresh_member fresh (known g found), Option.isSome_none,
      Bool.false_eq_true, ite_false]
    exact keep g found
  obtain ⟨fam, prims⟩ := formed.fixed (r := .partials M :: r) keep' ext
  refine ⟨⟨fun g => ?_, h.closed.fact⟩, fam, prims, fun found => ⟨(h.operations found).1,
    keep' _ (formed.pure.ordered.called (load_operations B r ▸ found))⟩, fun {g A t} found => ?_,
    fun {p d} found => ?_, fun scope => ?_⟩
  · simp only [Closing.extend]
    split
    · rename_i e
      obtain ⟨d, e⟩ := Option.isSome_iff_exists.mp e
      exact shut g d e
    · exact h.closed.name g
  · have found' : (load B r).sig.definitions g = some (A, t) := found
    rw [extend_agrees fresh u (closed.definitions found').1,
      extend_agrees fresh u (closed.definitions found').2]
    have none := fresh_member fresh (g := g) (.inl (by rw [found']; rfl))
    simp only [Closing.extend, none, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact h.total found'
  · simp only [opaques, Option.or_eq_some_iff] at found
    rcases found with here | ⟨none, old⟩
    · rw [extend_agrees fresh u (types d (member_mem here).1)]
      simp only [Closing.extend, here, Option.isSome_some, ite_true]
      exact typed p d here
    · rw [extend_agrees fresh u (closed.partials old)]
      simp only [Closing.extend, none, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact h.partialConst old
  · cases scope with
    | there scope =>
      rw [extend_agrees fresh u (closed.facts scope)]
      exact h.runFact scope

/-- what the checks of a partial block give to its unrolling. -/
theorem unroll_scoped (closed : κ.Closed) (witness : ∀ d ∈ M, d.witness.Scoped 0)
    (body : ∀ d ∈ M, d.body.Scoped 0) (j p : Nat) : (unroll κ M j p).Scoped 0 := by
  induction j generalizing p with
  | zero =>
    simp only [unroll]
    cases e : member M p with
    | none => exact closed.name p
    | some d => exact Tm.close_scoped closed (witness d (member_mem e).1)
  | succ j ih =>
    simp only [unroll]
    have shut : (κ.extend M (unroll κ M j)).Closed := by
      refine ⟨fun g => ?_, closed.fact⟩
      simp only [Closing.extend]
      split
      · exact ih g
      · exact closed.name g
    cases e : member M p with
    | none => exact closed.name p
    | some d => exact Tm.close_scoped shut (body d (member_mem e).1)

/-- **typing of unrollings at any depth.** over a well-typed interpretation of the prefix, the
unrolling of a constant of the block has the translated type at every depth. the type is translated
by the interpretation of the prefix, which no depth of the block changes. -/
theorem unroll_typed (h : Translates (stratified run) B r T κ) (formed : B.Formed)
    (closed : Closed B r) (keep : κ.Keeps B.program.sig)
    (known : ∀ g, (B.program.sig.definitions g).isSome → Known B r g)
    (ext : Extends B.program.sig T) (fresh : ∀ d ∈ M, Fresh B r d.name)
    (check : ∀ d ∈ M, Checked (stratified run) B r d.type d.witness)
    (bodies : ∀ d ∈ M, Judge (stratified run) B (.partials M :: r) [] (.typed d.body d.type))
    (j : Nat) {p : Nat} {d : Partial} (here : member M p = some d) :
    Judg T [] (.typed (unroll κ M j p) (d.type.close κ)) := by
  have types : ∀ d ∈ M, d.type.Uses (Known B r) fun _ => True := fun d m =>
    (check d m).1.choose_spec.uses.mono (fun _ h => h) fun _ _ => trivial
  induction j generalizing p d with
  | zero =>
    simp only [unroll, here, Option.map_some, Option.getD_some]
    exact h.judg (check d (member_mem here).1).2
  | succ j ih =>
    simp only [unroll, here, Option.map_some, Option.getD_some]
    have shut := unroll_scoped (M := M) h.closed (fun d m => (check d m).2.scoped)
      (fun d m => (bodies d m).scoped) j
    have next := (h.block formed closed keep known ext fresh (unroll κ M j)
      (fun p _ _ => shut p) types fun p d e => ih e).judg (bodies d (member_mem here).1)
    simp only [Form.close] at next
    rw [extend_agrees fresh _ (types d (member_mem here).1)] at next
    exact next

/-- **every run fact of a signature is justified by an interpretation**: the translated boolean is
convertible to `True` in the translated prefix of the fact. -/
def Justified (B : Base) (depth : Nat → Nat) (r : Stages) : Prop :=
  ∀ {i earlier b budget}, HasFact r i earlier b budget →
    Judg (target B depth earlier).sig []
      (.equal (b.close (unrolling depth earlier)) truth boolType)

/-- what the induction on stages establishes. -/
structure Unrolled (run : Runtime → Expr → Nat → Nat → Val → Prop) (B : Base)
    (depth : Nat → Nat) (r : Stages) : Prop where
  /-- the target is the base with finitely many definitions. -/
  defines : DefinesOver B.program.sig (target B depth r).sig
  /-- the target defines no new name. -/
  domain : ∀ g, (load B r).sig.definitions g = none →
    (target B depth r).sig.definitions g = none
  /-- the interpretation is a translation into the target. -/
  translates : Translates (stratified run) B r (target B depth r).sig (unrolling depth r)

/-- the interpretation keeps the names of the base. -/
theorem WellFormed.keeps (h : WellFormed K B r) (depth : Nat → Nat) :
    (unrolling depth r).Keeps B.program.sig :=
  fun _ found => unrolling_total (h.base_known found).2

/-- the booleans are a type with `True` in every extension of a formed base. -/
theorem Base.Formed.bool (formed : B.Formed) (ext : Extends B.program.sig T) (Γ : Ctx) :
    Judg T Γ (.typed boolType (.sort 0)) ∧ Judg T Γ (.typed truth boolType) ∧
      Judg T Γ (.typed falsity boolType) := by
  have found : T.families 0 = some boolFamily := ext.families formed.booleans
  have type : Judg T Γ (.typed boolType (.sort 0)) :=
    (bool_checked T).form found rfl .nil .nil
  exact ⟨type, .con (F := boolFamily) (C := ⟨[], .nil⟩) found rfl rfl .nil .nil type,
    .con (F := boolFamily) (C := ⟨[], .nil⟩) found rfl rfl .nil .nil type⟩

/-- reflexivity proves the translated statement of a justified run fact. -/
theorem Base.Formed.justify (formed : B.Formed) (ext : Extends B.program.sig T) {b : Tm}
    (eq : Judg T [] (.equal b truth boolType)) :
    Judg T [] (.typed reflTrue (.id boolType b truth)) := by
  obtain ⟨type, yes, _⟩ := formed.bool ext []
  exact .conv (.refl type yes) (.idCong (.reflexive type) (.symm eq) (.reflexive yes))

/-- the target of a checked definition. -/
theorem Translates.checked {A t : Tm} (h : Translates K B r T κ) (check : Checked K B r A t) :
    DefinitionChecked T (A.close κ) (t.close κ) :=
  ⟨Tm.close_scoped h.closed check.1.choose_spec.scoped, Tm.close_scoped h.closed check.2.scoped,
    ⟨_, h.judg check.1.choose_spec⟩, h.judg check.2⟩

/-- **a translation extends over a total definition** which the target declares with its translated
type and body. -/
theorem Translates.total_stage {g : Nat} {A t : Tm} (h : Translates (stratified run) B r T κ)
    (ext : Extends T T') (name : κ.name g = .const g)
    (check : DefinitionChecked T (A.close κ) (t.close κ))
    (look : T'.definitions g = some (A.close κ, t.close κ)) :
    Translates (stratified run) B (.total g A t :: r) T' κ := by
  have tr' := h.extend ext
  refine ⟨tr'.closed, tr'.families, tr'.primitives, tr'.operations, fun {g' A' t'} found => ?_,
    tr'.partialConst, fun scope => ?_⟩
  · change insertAt _ _ _ _ = _ at found
    unfold insertAt at found
    split at found
    · rename_i e
      cases found
      rw [e, name]
      obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := check
      exact ⟨.const look ca cb (dA.extend ext) (dt.extend ext),
        .unfold look ca cb (dA.extend ext) (dt.extend ext)⟩
    · exact tr'.total found
  · cases scope with
    | there scope => exact tr'.runFact scope

/-- **a translation extends over a structural block** which the target declares with its translated
types and recursor terms. -/
theorem Translates.block_stage {Bl : Block} {types : Nat → Tm} {F : Family}
    (h : Translates (stratified run) B r T κ) (ext : Extends T T')
    (found : (load B r).sig.families Bl.family = some F)
    (name : ∀ j M, F.members[j]? = some M → κ.name (Bl.first + j) = .const (Bl.first + j))
    (check : ∀ j M, F.members[j]? = some M →
      DefinitionChecked T ((types j).close κ) ((Bl.kernel j M).close κ))
    (look : ∀ j M, F.members[j]? = some M → T'.definitions (Bl.first + j) =
      some ((types j).close κ, (Bl.kernel j M).close κ)) :
    Translates (stratified run) B (.block Bl types :: r) T' κ := by
  have tr' := h.extend ext
  refine ⟨tr'.closed, ?_, ?_, ?_, fun {g A t} here => ?_, tr'.partialConst, fun scope => ?_⟩
  · rw [(load_tables B (.block Bl types :: r)).1, ← (load_tables B r).1]
    exact tr'.families
  · rw [(load_tables B (.block Bl types :: r)).2, ← (load_tables B r).2]
    exact tr'.primitives
  · rw [load_operations B (.block Bl types :: r), ← load_operations B r]
    exact tr'.operations
  · rw [load_block found] at here
    rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨old, same⟩
    · rw [((load B r).addBlock_new (runtimeName r) Bl types m).1] at here
      cases here
      rw [name j M m]
      obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := check j M m
      exact ⟨.const (look j M m) ca cb (dA.extend ext) (dt.extend ext),
        .unfold (look j M m) ca cb (dA.extend ext) (dt.extend ext)⟩
    · rw [same] at here
      exact tr'.total here
  · cases scope with
    | there scope => exact tr'.runFact scope

/-- a translation extends over a run fact with a proof of its translated statement. -/
theorem Translates.fact_stage {b : Tm} {budget : Nat} (h : Translates (stratified run) B r T κ)
    (proof : Judg T [] (.typed (κ.fact r.length) (.id boolType (b.close κ) truth))) :
    Translates (stratified run) B (.fact b budget :: r) T κ := by
  refine ⟨h.closed, h.families, h.primitives, h.operations, h.total, h.partialConst,
    fun scope => ?_⟩
  cases scope with
  | here => exact proof
  | there scope => exact h.runFact scope

/-- a translation of a formed base which keeps its names. -/
theorem Base.Formed.translates (formed : B.Formed) (keep : ∀ g, κ.name g = .const g)
    (fact : ∀ i, (κ.fact i).Scoped 0) :
    Translates (stratified run) B [] B.program.sig κ := by
  have keep' : κ.Keeps B.program.sig := fun g _ => keep g
  obtain ⟨fam, prims⟩ := formed.fixed (r := []) keep' (.refl _)
  refine ⟨⟨fun g => keep g ▸ trivial, fact⟩, fam, prims, fun found => ⟨found, keep _⟩,
    fun {g A t} found => ?_, fun found => (by cases found), fun scope => (by cases scope)⟩
  obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := formed.pure.ordered.definition found
  rw [show A.close _ = A from dA.fixed keep', show t.close _ = t from dt.fixed keep', keep]
  exact ⟨.const found ca cb dA dt, .unfold found ca cb dA dt⟩

/-- **typing of unrollings, for a signature.** for every choice of block depths which justifies the
run facts, the interpretation by unrolling is a translation into the base extended by the
translated total declarations. -/
theorem WellFormed.unrolled (h : WellFormed (stratified run) B r)
    (just : Justified B depth r) : Unrolled run B depth r := by
  induction h with
  | base formed =>
    exact ⟨.refl, fun _ h => h, formed.translates (fun _ => rfl) fun _ => by
      simp [unrolling, Tm.Scoped]⟩
  | @total r g A t _ fresh check _ ih =>
    obtain ⟨defines, domain, tr⟩ := ih fun f => just (.there f)
    have chk := tr.checked check
    have free := domain g fresh.1
    refine ⟨.define defines free chk, fun g' h => ?_, tr.total_stage (.define _ _ free)
      (unrolling_total fresh.2) chk (by simp [target, Program.addTotal, Signature.define,
        insertAt])⟩
    change insertAt _ _ _ _ = _ at h ⊢
    unfold insertAt at h ⊢
    split at h
    · cases h
    · rename_i ne
      rw [ite_eq_right ne]
      exact domain g' h
  | @block r Bl types F wf found check ih =>
    obtain ⟨defines, domain, tr⟩ := ih fun f => just (.there f)
    have fixed := (tr.families found).2
    have kernel : ∀ j M, F.members[j]? = some M →
        (Bl.kernel j M).close (unrolling depth r) = (Bl.close (unrolling depth r)).kernel j M :=
      fun j M m => Bl.kernel_close tr.closed j (fixed.members M (List.mem_of_getElem? m))
        (Block.params_spine (check j M m).2.1.2.uses)
    have chk : ∀ j M, F.members[j]? = some M →
        (target B depth r).sig.definitions (Bl.first + j) = none ∧
          DefinitionChecked (target B depth r).sig ((types j).close (unrolling depth r))
            ((Bl.close (unrolling depth r)).kernel j M) := by
      intro j M m
      obtain ⟨fresh, c, _⟩ := check j M m
      exact ⟨domain _ fresh.1, kernel j M m ▸ tr.checked c⟩
    have more : DefinesOver (target B depth r).sig (target B depth (.block Bl types :: r)).sig := by
      rw [target_block found]
      exact (target B depth r).addBlock_defines (B := Bl.close (unrolling depth r)) totalName chk
    refine ⟨defines.trans more, fun g h => ?_, tr.block_stage more.extends found
      (fun j M m => unrolling_total (check j M m).1.2)
      (fun j M m => kernel j M m ▸ (chk j M m).2) fun j M m => ?_⟩
    · rw [load_block found] at h
      rw [target_block found]
      rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
        ⟨j, M, m, rfl⟩ | ⟨old, same⟩
      · rw [((load B r).addBlock_new (runtimeName r) Bl types m).1] at h
        cases h
      · rw [same] at h
        exact ((target B depth r).addBlock_old (B := Bl.close (unrolling depth r)) totalName _
          old).1.trans (domain g h)
    · rw [target_block found, kernel j M m]
      exact ((target B depth r).addBlock_new totalName (Bl.close (unrolling depth r)) _ m).1
  | @partials r M wf nodup fresh check bodies run ih =>
    obtain ⟨defines, domain, tr⟩ := ih fun f => just (.there f)
    have known : ∀ g, (B.program.sig.definitions g).isSome → Known B r g :=
      fun g h => .inl (wf.base_known h).1
    have shut := unroll_scoped (M := M) tr.closed (fun d m => (check d m).2.scoped)
      (fun d m => (bodies d m).scoped) (depth r.length)
    refine ⟨defines, domain, tr.block wf.formed wf.closed (wf.keeps depth) known defines.extends
      fresh _ (fun p _ _ => shut p) (fun d m => (check d m).1.choose_spec.uses.mono
        (fun _ h => h) fun _ _ => trivial) fun p d here => ?_⟩
    exact unroll_typed tr wf.formed wf.closed (wf.keeps depth) known defines.extends fresh check
      bodies _ here
  | @fact r b budget steps unfoldings wf typed _ _ _ ih =>
    obtain ⟨defines, domain, tr⟩ := ih fun f => just (.there f)
    refine ⟨defines, domain, tr.fact_stage ?_⟩
    rw [unrolling_fact]
    exact wf.formed.justify defines.extends (just .here)

end LambdaP.Full.Stages
