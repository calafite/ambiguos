/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.ErasureMap
import LambdaP.Stages.Witness

/-!
# the presentation with auxiliary globals

at depth `k` a partial constant `p` becomes the transparent constants `p_0, ..., p_k`, declared by
depth across its block. the body of `p_0` is the translated witness. the body of `p_{j+1}` is the
translated body with every constant `q` of the block replaced by `q_j`. every constant of an
earlier block is replaced by its version at depth `k`, and every run fact by reflexivity.

the names of the auxiliary constants are given by an injective function with values outside the
signature. the last theorem of the file finds one for every signature.
-/

set_option autoImplicit false

namespace LambdaP.Full

/-- adds a list of definitions, the last of the list first. -/
def Program.addTotals (P : Program) : List (Nat × Tm × Tm) → Program
  | [] => P
  | (g, A, t) :: rest => (P.addTotals rest).addTotal totalName g A t

/-- adding a checked definition is a stage of the pure target. -/
theorem Pure.addTotal {P : Program} {g : Nat} {A t : Tm} (h : Pure P)
    (fresh : P.sig.definitions g = none) (check : DefinitionChecked P.sig A t)
    (ok : Erasable P.sig t) (code : (erase P.sig t).isSome = true) :
    Pure (P.addTotal totalName g A t) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp code
  have built := Pure.define h fresh check ok he
  have same : P.addTotal totalName g A t = ⟨P.sig.define g A t, insertAt P.bodies g e⟩ := by
    unfold Program.addTotal
    congr 1
    funext i
    simp only [insertAt]
    split
    · exact he
    · rfl
  rwa [same]

/-- the conditions on a list of definitions which are checked in one signature. -/
structure Batch (P : Program) (l : List (Nat × Tm × Tm)) : Prop where
  distinct : (l.map Prod.fst).Nodup
  fresh : ∀ x ∈ l, P.sig.definitions x.1 = none
  checked : ∀ x ∈ l, DefinitionChecked P.sig x.2.1 x.2.2
  erasable : ∀ x ∈ l, Erasable P.sig x.2.2
  code : ∀ x ∈ l, (erase P.sig x.2.2).isSome = true

/-- a checked definition stays checked in an extension. -/
theorem DefinitionChecked.extend {S T : Signature} {A t : Tm} (h : DefinitionChecked S A t)
    (ext : Extends S T) : DefinitionChecked T A t :=
  ⟨h.1, h.2.1, ⟨_, h.2.2.1.choose_spec.extend ext⟩, h.2.2.2.extend ext⟩

namespace Stages

open LambdaP.Full.PlainExamples

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {B : Base} {r : Stages}
  {M : List Partial} {aux : Nat → Nat → Nat} {k : Nat}

/-- **a pure extension of the base** by finitely many total definitions and structural blocks. -/
inductive Extension (B : Base) : Program → Prop
  | base : Extension B B.program
  | total {P : Program} {g : Nat} {A t : Tm} : Extension B P → P.sig.definitions g = none →
      DefinitionChecked P.sig A t → Erasable P.sig t → (erase P.sig t).isSome = true →
      Extension B (P.addTotal totalName g A t)
  | block {P : Program} {Bl : Block} {F : Family} {types : Nat → Tm} : Extension B P →
      Bl.Checked P.sig F types → Extension B (P.addBlock totalName Bl F types)

/-- a pure extension of a pure base is a pure program. -/
theorem Extension.pure {P : Program} (h : Extension B P) (base : Pure B.program) : Pure P := by
  induction h with
  | base => exact base
  | total _ fresh check ok code ih => exact ih.addTotal fresh check ok code
  | block _ check ih => exact .block ih check

/-- a pure extension adds only definitions. -/
theorem Extension.defines {P : Program} (h : Extension B P) :
    DefinesOver B.program.sig P.sig := by
  induction h with
  | base => exact .refl
  | total _ fresh check _ _ ih => exact .define ih fresh check
  | block _ check ih =>
    exact ih.trans (Program.addBlock_defines _ totalName fun j M m =>
      ⟨(check.2 j M m).1, (check.2 j M m).2.1⟩)

/-- a pure extension keeps the runtime code of the definitions of the base. -/
theorem Extension.bodies {P : Program} (h : Extension B P) {g : Nat}
    (known : (B.program.sig.definitions g).isSome = true) : P.bodies g = B.program.bodies g := by
  obtain ⟨d, found⟩ := Option.isSome_iff_exists.1 known
  induction h with
  | base => rfl
  | @total P h A t prev fresh _ _ _ ih =>
    have ne : g ≠ h := by
      rintro rfl
      rw [prev.defines.extends.definitions found] at fresh
      cases fresh
    simp only [Program.addTotal, ite_eq_right ne]
    exact ih
  | @block P Bl F types prev check ih =>
    refine (P.addBlock_old totalName types fun j M m e => ?_).2.trans ih
    have free := (check.2 j M m).1
    rw [← e, prev.defines.extends.definitions found] at free
    cases free

/-- a pure extension has the higher-order primitives of the base, with the same bodies. -/
theorem Extension.entry {P : Program} (h : Extension B P) (base : Pure B.program) (g : Nat) :
    P.entry g = B.program.entry g := by
  unfold Program.entry
  rw [h.defines.operations]
  cases found : B.program.sig.operations g with
  | none => rfl
  | some ks => rw [h.bodies (base.ordered.called found)]

/-- what a program knows after a list of definitions. -/
structure Batched (B : Base) (P Q : Program) (l : List (Nat × Tm × Tm)) : Prop where
  extension : Extension B Q
  defines : DefinesOver P.sig Q.sig
  here : ∀ x ∈ l, Q.sig.definitions x.1 = some x.2 ∧ Q.bodies x.1 = erase P.sig x.2.2
  old : ∀ g, g ∉ l.map Prod.fst →
    Q.sig.definitions g = P.sig.definitions g ∧ Q.bodies g = P.bodies g

/-- **a list of definitions checked in one program extends it.** -/
theorem Extension.addTotals {P : Program} (h : Extension B P) {l : List (Nat × Tm × Tm)}
    (b : Batch P l) :
    Batched B P (P.addTotals l) l := by
  induction l with
  | nil => exact ⟨h, .refl, fun _ m => (by cases m), fun _ _ => ⟨rfl, rfl⟩⟩
  | cons x rest ih =>
    obtain ⟨g, A, t⟩ := x
    have distinct := b.distinct
    simp only [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨extension, defines, here, old⟩ := ih ⟨distinct.2, fun x m => b.fresh x (by simp [m]),
      fun x m => b.checked x (by simp [m]), fun x m => b.erasable x (by simp [m]),
      fun x m => b.code x (by simp [m])⟩
    have mem : (g, A, t) ∈ (g, A, t) :: rest := by simp
    have fam := defines.tables.1
    have same : erase (P.addTotals rest).sig t = erase P.sig t := eraseWith_families fam _ _ _
    have unused : (P.addTotals rest).sig.definitions g = none :=
      (old g distinct.1).1.trans (b.fresh _ mem)
    have check := (b.checked _ mem).extend defines.extends
    refine ⟨extension.total unused check ((b.erasable _ mem).families fam)
      (by rw [same]; exact b.code _ mem), .define defines unused check, fun x m => ?_,
      fun i no => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · simp only [Program.addTotals, Program.addTotal, Signature.define, insertAt, ite_true]
        exact ⟨trivial, same⟩
      · have ne : x.1 ≠ g := by
          intro e
          exact distinct.1 (e ▸ List.mem_map_of_mem m)
        simp only [Program.addTotals, Program.addTotal, Signature.define, insertAt,
          ite_eq_right ne]
        exact here x m
    · simp only [List.map_cons, List.mem_cons, not_or] at no
      simp only [Program.addTotals, Program.addTotal, Signature.define, insertAt,
        ite_eq_right no.1]
      exact old i no.2

/-- names for the auxiliary constants: distinct for distinct constants and depths, and not used by
the signature. -/
structure Auxiliary (B : Base) (r : Stages) (aux : Nat → Nat → Nat) : Prop where
  injective : ∀ {p j q i}, aux p j = aux q i → p = q ∧ j = i
  unused : ∀ p j, ¬ Known B r (aux p j)

/-- **the translation by auxiliary globals**: a partial constant becomes its version at depth `k`,
and a run fact becomes reflexivity. -/
def dagger (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) : Closing :=
  ⟨fun g => if (opaques r g).isSome then .const (aux g k) else .const g, fun _ => reflTrue⟩

/-- the translation of the bodies at depth `j + 1` of a block: the constants of the block go to
depth `j` and those of earlier blocks to depth `k`. -/
def step (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) (j : Nat) : Closing :=
  (dagger aux k r).extend M fun q => .const (aux q j)

/-- the body of an auxiliary constant at a depth. -/
def layerBody (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) :
    Nat → Partial → Tm
  | 0, d => d.witness.close (dagger aux k r)
  | j + 1, d => d.body.close (step aux k r M j)

/-- the auxiliary constants of a block at one depth. -/
def layer (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) (j : Nat) :
    List (Nat × Tm × Tm) :=
  M.map fun d => (aux d.name j, d.type.close (dagger aux k r), layerBody aux k r M j d)

/-- the auxiliary constants of a block up to a depth, the smaller depths first. -/
def layers (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) (P : Program) :
    Nat → Program
  | 0 => P.addTotals (layer aux k r M 0)
  | j + 1 => (layers aux k r M P j).addTotals (layer aux k r M (j + 1))

/-- **the pure signature which presents the unrolling at depth `k`.** -/
def present (B : Base) (aux : Nat → Nat → Nat) (k : Nat) : Stages → Program
  | [] => B.program
  | .total g A t :: r =>
    (present B aux k r).addTotal totalName g (A.close (dagger aux k r)) (t.close (dagger aux k r))
  | .block Bl types :: r =>
    match (load B r).sig.families Bl.family with
    | some F => (present B aux k r).addBlock totalName (Bl.close (dagger aux k r)) F
        fun j => (types j).close (dagger aux k r)
    | none => present B aux k r
  | .partials M :: r => layers aux k r M (present B aux k r) k
  | .fact _ _ :: r => present B aux k r

/-- the presentation of a structural block over a known family. -/
theorem present_block {Bl : Block} {types : Nat → Tm} {F : Family}
    (found : (load B r).sig.families Bl.family = some F) :
    present B aux k (.block Bl types :: r) =
      (present B aux k r).addBlock totalName (Bl.close (dagger aux k r)) F
        fun j => (types j).close (dagger aux k r) := by
  simp only [present, found]

/-- the type and the body of an auxiliary constant, in the prefix where its block is declared. -/
def auxEntry (aux : Nat → Nat → Nat) (k : Nat) : Stages → Nat → Nat → Tm × Tm
  | [], _, _ => (.void, .void)
  | .partials M :: r, p, j =>
    match member M p with
    | some d => (d.type.close (dagger aux k r), layerBody aux k r M j d)
    | none => auxEntry aux k r p j
  | _ :: r, p, j => auxEntry aux k r p j

/-- the runtime names of the presentation. the function gives the depth at which each partial
constant is read. -/
def placeName (aux : Nat → Nat → Nat) (depth : Nat → Nat) : Name → Name
  | .total n => .total n
  | .part p => totalName (aux p (depth p))
  | .aux p j => totalName (aux p j)

/-- the number of the block of a partial constant, zero for the other names. -/
def blockOf : Stages → Nat → Nat
  | [], _ => 0
  | .partials M :: r, p => if (member M p).isSome then r.length + 1 else blockOf r p
  | _ :: r, p => blockOf r p

/-- the depths read by the body of `p` at depth `j + 1`. -/
def stepDepth (k : Nat) (r : Stages) (p j : Nat) : Nat → Nat :=
  fun q => if blockOf r q = blockOf r p then j else k

/-- the erasure of the witness of a partial constant, in the prefix where it is checked. -/
def witnessCode (B : Base) : Stages → Nat → Option Expr
  | [], _ => none
  | .partials M :: r, p =>
    match member M p with
    | some d => sourceCode B r d.witness
    | none => witnessCode B r p
  | _ :: r, p => witnessCode B r p

/-- the translation by auxiliary globals renames constants. -/
theorem dagger_renames (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) :
    (dagger aux k r).Renames fun g => if (opaques r g).isSome then aux g k else g := by
  refine ⟨fun g => ?_, fun _ => .inl ⟨_, _, rfl⟩⟩
  simp only [dagger]
  split <;> rfl

/-- the translation of a body renames constants. -/
theorem step_renames (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) (j : Nat) :
    (step aux k r M j).Renames fun g => if (member M g).isSome then aux g j
      else if (opaques r g).isSome then aux g k else g := by
  refine ⟨fun g => ?_, fun _ => .inl ⟨_, _, rfl⟩⟩
  simp only [step, Closing.extend, dagger]
  split
  · rfl
  · split <;> rfl

/-- at depth `k` the translation of a body is the translation of the signature with its block. -/
theorem step_top (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) :
    step aux k r M k = dagger aux k (.partials M :: r) := by
  simp only [step, Closing.extend, dagger, opaques]
  congr 1
  funext g
  by_cases a : (member M g).isSome <;> by_cases b : (opaques r g).isSome <;>
    simp [Option.isSome_or, a, b]

/-- every constant supplied by the translation is closed. -/
theorem dagger_closed (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) :
    (dagger aux k r).Closed := by
  refine ⟨fun g => ?_, fun _ => by simp [dagger, Tm.Scoped]⟩
  simp only [dagger]
  split <;> trivial

/-- **the erasure identity** for the translation by auxiliary globals. -/
theorem sourceCode_dagger {T : Signature} (fam : T.families = (load B r).sig.families) (t : Tm) :
    erase T (t.close (dagger aux k r)) =
      (sourceCode B r t).map (Expr.mapNames (placeName aux fun _ => k)) := by
  refine erase_identity (dagger_renames aux k r) fam (fun g => ?_) (fun _ _ => rfl) t
  simp only [runtimeName]
  split <;> rfl

/-- the erasure identity for the bodies of a block, which read their own block at the previous
depth. -/
theorem sourceCode_step {T : Signature} (fam : T.families = (load B r).sig.families)
    {p : Nat} {d : Partial} (here : member M p = some d)
    (bounded : ∀ q, blockOf r q ≤ r.length) (j : Nat) (t : Tm) :
    erase T (t.close (step aux k r M j)) =
      (sourceCode B (.partials M :: r) t).map
        (Expr.mapNames (placeName aux (stepDepth k (.partials M :: r) p j))) := by
  refine erase_identity (step_renames aux k r M j) fam (fun g => ?_) (fun _ _ => rfl) t
  have small := bounded g
  have ne : blockOf r g ≠ r.length + 1 := by omega
  by_cases a : (member M g).isSome <;> by_cases b : (opaques r g).isSome <;>
    simp [runtimeName, opaques, Option.isSome_or, placeName, stepDepth, blockOf, here, a, b, ne,
      totalName]

/-- blocks are numbered from one to the number of stages. -/
theorem blockOf_le (r : Stages) (p : Nat) : blockOf r p ≤ r.length := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons st r ih =>
    cases st with
    | partials M =>
      simp only [blockOf, List.length_cons]
      split <;> omega
    | _ => simp only [blockOf, List.length_cons]; omega

/-- the block number of a partial constant is not zero. -/
theorem blockOf_pos {p : Nat} (h : (opaques r p).isSome) : 0 < blockOf r p := by
  induction r with
  | nil => cases h
  | cons st r ih =>
    cases st with
    | partials M =>
      simp only [blockOf]
      split
      · omega
      · rename_i none
        refine ih ?_
        simpa [opaques, Option.isSome_or, none] using h
    | _ => exact ih h

/-- a name which is not partial has block number zero. -/
theorem blockOf_zero {p : Nat} (h : opaques r p = none) : blockOf r p = 0 := by
  induction r with
  | nil => rfl
  | cons st r ih =>
    cases st with
    | partials M =>
      simp only [opaques, Option.or_eq_none_iff] at h
      simp only [blockOf, h.1, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact ih h.2
    | _ => exact ih h

/-- **the presentation of a well-formed prefix**, with the equations of its runtime environment. -/
structure Presented (run : Runtime → Expr → Nat → Nat → Val → Prop) (B : Base)
    (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) : Prop where
  /-- the presentation is a pure extension of the base. -/
  extension : Extension B (present B aux k r)
  /-- its definitions are the translated total definitions and the auxiliary constants. -/
  definitions : ∀ {g d}, (present B aux k r).sig.definitions g = some d →
    (∃ A t, (load B r).sig.definitions g = some (A, t) ∧
      d = (A.close (dagger aux k r), t.close (dagger aux k r))) ∨
    ∃ p j, j ≤ k ∧ (opaques r p).isSome ∧ g = aux p j ∧ d = auxEntry aux k r p j
  /-- the translation by auxiliary globals preserves typing and conversion. -/
  translates : Translates (stratified run) B r (present B aux k r).sig (dagger aux k r)
  /-- `E'(d) = E(d)†` for every total `d`. -/
  total : ∀ g, ((load B r).sig.definitions g).isSome → (present B aux k r).bodies g =
    ((load B r).bodies g).map (Expr.mapNames (placeName aux fun _ => k))
  /-- `E'(p_0) = |w_p|†`. -/
  witness : ∀ p, (opaques r p).isSome → (present B aux k r).bodies (aux p 0) =
    (witnessCode B r p).map (Expr.mapNames (placeName aux fun _ => k))
  /-- `E'(p_{j+1})` is `E(p)` with its own block at depth `j` and earlier blocks at depth `k`. -/
  body : ∀ p j, (opaques r p).isSome → j < k → (present B aux k r).bodies (aux p (j + 1)) =
    (partialCode B r p).map (Expr.mapNames (placeName aux (stepDepth k r p j)))

/-- the presentation is the base with finitely many definitions. -/
theorem Presented.defines (h : Presented run B aux k r) :
    DefinesOver B.program.sig (present B aux k r).sig := h.extension.defines

/-- auxiliary names for a signature serve its prefixes. -/
theorem Auxiliary.tail {st : Stage} {K : Calculus} (h : Auxiliary B (st :: r) aux)
    (wf : WellFormed K B (st :: r)) : Auxiliary B r aux :=
  ⟨h.injective, fun p j known => h.unused p j (wf.known_cons known)⟩

/-- a new total name is not defined in the presentation. -/
theorem Presented.fresh {st : Stage} (h : Presented run B aux k r)
    (names : Auxiliary B (st :: r) aux) {g : Nat} (fresh : (load B r).sig.definitions g = none)
    (known : Known B (st :: r) g) : (present B aux k r).sig.definitions g = none := by
  cases e : (present B aux k r).sig.definitions g with
  | none => rfl
  | some d =>
    rcases h.definitions e with ⟨A, t, old, _⟩ | ⟨q, i, _, _, same, _⟩
    · rw [fresh] at old; cases old
    · exact (names.unused q i (same ▸ known)).elim

/-- an auxiliary name of a constant is not a total name, nor an auxiliary name of another one. -/
theorem Presented.unused (h : Presented run B aux k r) (names : Auxiliary B r aux) {p j : Nat}
    (fresh : opaques r p = none) : (present B aux k r).sig.definitions (aux p j) = none := by
  cases e : (present B aux k r).sig.definitions (aux p j) with
  | none => rfl
  | some d =>
    rcases h.definitions e with ⟨A, t, known, _⟩ | ⟨q, i, _, known, same, _⟩
    · exact (names.unused p j (.inl (by rw [known]; rfl))).elim
    · obtain ⟨rfl, _⟩ := names.injective same
      rw [fresh] at known
      cases known

/-- the facts about the auxiliary constants of one block, up to a depth. -/
structure Layered (B : Base) (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial)
    (P Q : Program) (j : Nat) : Prop where
  extension : Extension B Q
  defines : DefinesOver P.sig Q.sig
  here : ∀ i ≤ j, ∀ d ∈ M, Q.sig.definitions (aux d.name i) =
      some (d.type.close (dagger aux k r), layerBody aux k r M i d) ∧
    Q.bodies (aux d.name i) = erase P.sig (layerBody aux k r M i d)
  old : ∀ g, (∀ d ∈ M, ∀ i ≤ j, g ≠ aux d.name i) →
    Q.sig.definitions g = P.sig.definitions g ∧ Q.bodies g = P.bodies g

/-- the names of a layer. -/
theorem layer_names (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (M : List Partial) (j : Nat) :
    (layer aux k r M j).map Prod.fst = M.map fun d => aux d.name j := by
  simp only [layer, List.map_map, Function.comp_def]

/-- the names of a layer are distinct. -/
theorem layer_nodup (inj : ∀ {p j q i}, aux p j = aux q i → p = q ∧ j = i)
    (nodup : (M.map Partial.name).Nodup) (j : Nat) :
    ((layer aux k r M j).map Prod.fst).Nodup := by
  rw [layer_names, show (M.map fun d => aux d.name j) =
    (M.map Partial.name).map fun p => aux p j by rw [List.map_map]; rfl]
  exact List.pairwise_map.mpr (nodup.imp fun ne e => ne (inj e).1)

/-- the constants of a block at one depth give a translation of the signature with the block. -/
theorem Layered.translates {P Q : Program} {j i : Nat} (h : Layered B aux k r M P Q j) (le : i ≤ j)
    (prev : Translates (stratified run) B r P.sig (dagger aux k r)) (wf : WellFormed
      (stratified run) B r) (base : DefinesOver B.program.sig P.sig)
    (fresh : ∀ d ∈ M, Fresh B r d.name)
    (check : ∀ d ∈ M, Checked (stratified run) B r d.type d.witness) :
    Translates (stratified run) B (.partials M :: r) Q.sig (step aux k r M i) := by
  have sig := (h.extension.pure wf.formed.pure).ordered
  refine (prev.extend h.defines.extends).block wf.formed wf.closed ?_
    (fun g f => .inl (wf.base_known f).1) (base.trans h.defines).extends fresh _
    (fun _ _ _ => trivial) (fun d m => (check d m).1.choose_spec.uses.mono (fun _ h => h)
      fun _ _ => trivial) fun p d m => ?_
  · intro g f
    simp only [dagger, (wf.base_known f).2, Option.isSome_none, Bool.false_eq_true, ite_false]
  · obtain ⟨mem, rfl⟩ := member_mem m
    have look := (h.here i le d mem).1
    obtain ⟨ca, cb, ⟨_, dA⟩, dt⟩ := sig.definition look
    exact .const look ca cb dA dt

/-- **the auxiliary constants of a block are checked definitions.** -/
theorem layers_presented (h : Presented run B aux k r) (wf : WellFormed (stratified run) B r)
    (names : Auxiliary B r aux) (nodup : (M.map Partial.name).Nodup)
    (fresh : ∀ d ∈ M, Fresh B r d.name)
    (check : ∀ d ∈ M, Checked (stratified run) B r d.type d.witness)
    (bodies : ∀ d ∈ M, Judge (stratified run) B (.partials M :: r) [] (.typed d.body d.type))
    (ok : ∀ d ∈ M, Runnable B r d.witness ∧ Runnable B (.partials M :: r) d.body) (j : Nat) :
    Layered B aux k r M (present B aux k r) (layers aux k r M (present B aux k r) j) j := by
  have famP : (present B aux k r).sig.families = (load B r).sig.families :=
    h.defines.tables.1.trans (load_tables B r).1.symm
  have facts : ∀ T : Signature, Erasable T reflTrue := fun T => by simp [Erasable]
  induction j with
  | zero =>
    have batch : Batch (present B aux k r) (layer aux k r M 0) := by
      refine ⟨layer_nodup names.injective nodup 0, ?_, ?_, ?_, ?_⟩ <;> intro x m <;>
        simp only [layer, List.mem_map] at m <;> obtain ⟨d, mem, rfl⟩ := m
      · exact h.unused names (fresh d mem).2
      · exact h.translates.checked (check d mem)
      · exact (ok d mem).1.1.close (dagger_renames aux k r) (fun _ => facts _) famP
      · show (erase _ (d.witness.close (dagger aux k r))).isSome = true
        rw [sourceCode_dagger famP, Option.isSome_map]
        exact (ok d mem).1.2
    obtain ⟨extension, defines, here, old⟩ := h.extension.addTotals batch
    refine ⟨extension, defines, fun i le d mem => ?_, fun g no => old g ?_⟩
    · obtain rfl : i = 0 := by omega
      exact here (_, _, _) (List.mem_map_of_mem mem)
    · rw [layer_names]
      intro m
      obtain ⟨d, mem, rfl⟩ := List.mem_map.mp m
      exact no d mem 0 (Nat.le_refl _) rfl
  | succ j ih =>
    have famQ : (layers aux k r M (present B aux k r) j).sig.families = (load B r).sig.families :=
      ih.defines.tables.1.trans famP
    have tr := ih.translates (Nat.le_refl j) h.translates wf h.defines fresh check
    have batch : Batch (layers aux k r M (present B aux k r) j) (layer aux k r M (j + 1)) := by
      refine ⟨layer_nodup names.injective nodup _, ?_, ?_, ?_, ?_⟩ <;> intro x m <;>
        simp only [layer, List.mem_map] at m <;> obtain ⟨d, mem, rfl⟩ := m
      · refine (ih.old _ fun d' _ i le e => ?_).1.trans (h.unused names (fresh d mem).2)
        have := (names.injective e).2
        omega
      · have old := (h.translates.checked (check d mem)).extend ih.defines.extends
        have typed := tr.judg (bodies d mem)
        simp only [Form.close, step] at typed
        rw [extend_agrees fresh _ ((check d mem).1.choose_spec.uses.mono (fun _ h => h)
          fun _ _ => trivial)] at typed
        exact ⟨old.1, Tm.close_scoped tr.closed (bodies d mem).scoped, old.2.2.1, typed⟩
      · exact (ok d mem).2.1.close (step_renames aux k r M j) (fun _ => facts _) famQ
      · obtain ⟨d', here⟩ : ∃ d', member M d.name = some d' := by
          cases e : member M d.name with
          | some d' => exact ⟨d', rfl⟩
          | none => exact (by simpa using List.find?_eq_none.mp e d mem)
        show (erase _ (d.body.close (step aux k r M j))).isSome = true
        rw [sourceCode_step famQ here (blockOf_le r), Option.isSome_map]
        exact (ok d mem).2.2
    obtain ⟨extension, defines, here, old⟩ := ih.extension.addTotals batch
    refine ⟨extension, ih.defines.trans defines, fun i le d mem => ?_, fun g no => ?_⟩
    · rcases Nat.lt_or_eq_of_le le with small | rfl
      · have out := old (aux d.name i) (by
          rw [layer_names]
          intro m
          obtain ⟨d', _, e⟩ := List.mem_map.mp m
          have := (names.injective e).2
          omega)
        obtain ⟨a, b⟩ := ih.here i (by omega) d mem
        exact ⟨out.1.trans a, out.2.trans b⟩
      · obtain ⟨a, b⟩ := here (_, _, _) (List.mem_map_of_mem mem)
        exact ⟨a, b.trans (eraseWith_families ih.defines.tables.1 _ _ _)⟩
    · have out := old g (by
        rw [layer_names]
        intro m
        obtain ⟨d, mem, rfl⟩ := List.mem_map.mp m
        exact no d mem (j + 1) (Nat.le_refl _) rfl)
      obtain ⟨a, b⟩ := ih.old g fun d mem i le => no d mem i (by omega)
      exact ⟨out.1.trans a, out.2.trans b⟩

/-- **every run fact is settled in the presentation**: its translated boolean is convertible to
`True` in the presentation of its prefix. -/
def Settled (B : Base) (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) : Prop :=
  ∀ {i earlier b budget}, HasFact r i earlier b budget →
    Judg (present B aux k earlier).sig []
      (.equal (b.close (dagger aux k earlier)) truth boolType)

/-- a constant with a definition keeps its name. -/
theorem dagger_total {g : Nat} (h : opaques r g = none) : (dagger aux k r).name g = .const g := by
  simp only [dagger, h, Option.isSome_none, Bool.false_eq_true, ite_false]

/-- the depths read by a body do not change when a later block is declared. -/
theorem stepDepth_cons (fresh : ∀ d ∈ M, Fresh B r d.name) {p : Nat} (known : (opaques r p).isSome)
    (j : Nat) : stepDepth k (.partials M :: r) p j = stepDepth k r p j := by
  have none : member M p = none := fresh_member fresh (.inr known)
  funext q
  simp only [stepDepth, blockOf, none, Option.isSome_none, Bool.false_eq_true, ite_false]
  have small := blockOf_le r p
  have pos := blockOf_pos known
  split
  · rename_i here
    obtain ⟨d, e⟩ := Option.isSome_iff_exists.mp here
    obtain ⟨mem, rfl⟩ := member_mem e
    rw [blockOf_zero (fresh d mem).2, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

/-- a member found in a block with distinct names. -/
theorem member_name {p : Nat} {d : Partial} (h : member M p = some d) :
    d ∈ M ∧ member M d.name = some d := by
  obtain ⟨mem, e⟩ := member_mem h
  exact ⟨mem, e ▸ h⟩

/-- **the presentation of a well-formed signature is a pure program**, the translation into it
preserves typing and conversion, and its runtime environment satisfies the equations of the paper.
the premise is that the run facts are settled in their prefixes. -/
theorem WellFormed.presented (h : WellFormed (stratified run) B r) (names : Auxiliary B r aux)
    (settled : Settled B aux k r) : Presented run B aux k r := by
  induction h with
  | base formed =>
    refine ⟨.base, fun {g d} found => ?_, formed.translates (fun _ => rfl) fun _ => by
      simp [dagger, Tm.Scoped], fun g _ => ?_, fun _ no => (by cases no),
      fun _ _ no => (by cases no)⟩
    · obtain ⟨_, _, ⟨_, dA⟩, dt⟩ := formed.pure.ordered.definition (A := d.1) (t := d.2) found
      have keep : (dagger aux k []).Keeps B.program.sig := fun _ _ => rfl
      exact .inl ⟨d.1, d.2, found, by
        rw [show d.1.close _ = d.1 from dA.fixed keep, show d.2.close _ = d.2 from dt.fixed keep]⟩
    · exact (formed.pure.bodies_mapNames (fun _ _ => rfl) (fun _ => rfl) g).symm
  | @total r g A t wf fresh check ok ih =>
    have whole := WellFormed.total wf fresh check ok
    have pre := ih (names.tail whole) fun f => settled (.there f)
    have fam : (present B aux k r).sig.families = (load B r).sig.families :=
      pre.defines.tables.1.trans (load_tables B r).1.symm
    have known : Known B (.total g A t :: r) g :=
      .inl (by simp [load, Program.addTotal, Signature.define, insertAt])
    have free := pre.fresh names fresh.1 known
    have chk := pre.translates.checked check
    have code : erase (present B aux k r).sig (t.close (dagger aux k r)) = _ :=
      sourceCode_dagger fam t
    have other : ∀ p j, aux p j ≠ g := fun p j e => names.unused p j (e ▸ known)
    refine ⟨pre.extension.total free chk (ok.1.close (dagger_renames aux k r)
      (fun _ => by simp [dagger, Erasable]) fam) (by rw [code, Option.isSome_map]; exact ok.2),
      fun {g' d} found => ?_,
      pre.translates.total_stage (.define _ _ free) (dagger_total fresh.2) chk
        (by simp [present, Program.addTotal, Signature.define, insertAt]),
      fun g' some' => ?_, fun p some' => ?_, fun p j some' le => ?_⟩
    · change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · rename_i e
        cases found
        exact .inl ⟨A, t, by simp [load, Program.addTotal, Signature.define, insertAt, e], rfl⟩
      · rename_i ne
        rcases pre.definitions found with ⟨A', t', old, e⟩ | right
        · refine .inl ⟨A', t', ?_, e⟩
          show insertAt _ _ _ _ = _
          unfold insertAt
          rw [ite_eq_right ne]
          exact old
        · exact .inr right
    · simp only [present, Program.addTotal, load]
      split
      · exact code
      · rename_i ne
        refine pre.total g' ?_
        simpa [load, Program.addTotal, Signature.define, insertAt, ne] using some'
    · simp only [present, Program.addTotal, ite_eq_right (other p 0)]
      exact pre.witness p some'
    · simp only [present, Program.addTotal, ite_eq_right (other p (j + 1))]
      exact pre.body p j some' le
  | @block r Bl types F wf found check ih =>
    have whole := WellFormed.block wf found check
    have pre := ih (names.tail whole) fun f => settled (.there f)
    have fam : (present B aux k r).sig.families = (load B r).sig.families :=
      pre.defines.tables.1.trans (load_tables B r).1.symm
    have fixed := (pre.translates.families found).2
    have kernel : ∀ j M, F.members[j]? = some M →
        (Bl.kernel j M).close (dagger aux k r) = (Bl.close (dagger aux k r)).kernel j M :=
      fun j M m => Bl.kernel_close (dagger_closed aux k r) j
        (fixed.members M (List.mem_of_getElem? m)) (Block.params_spine (check j M m).2.1.2.uses)
    have known : ∀ j M, F.members[j]? = some M → Known B (.block Bl types :: r) (Bl.first + j) := by
      intro j M m
      refine .inl ?_
      rw [load_block found, ((load B r).addBlock_new (runtimeName r) Bl types m).1]
      rfl
    have code : ∀ j M,
        runtimeWith totalName (Bl.close (dagger aux k r)) (present B aux k r).sig F j M = (runtimeWith (runtimeName r) Bl (load B r).sig F j M).map
          (Expr.mapNames (placeName aux fun _ => k)) := by
      intro j M
      refine runtimeWith_close (dagger_renames aux k r) fam (fun g => ?_) (fun _ _ => rfl)
        (fun _ => rfl) Bl F j M
      simp only [runtimeName]
      split <;> rfl
    have chk : (Bl.close (dagger aux k r)).Checked (present B aux k r).sig F
        fun j => (types j).close (dagger aux k r) := by
      refine ⟨(pre.translates.families found).1, fun j M m => ?_⟩
      obtain ⟨fresh, c, ok, some'⟩ := check j M m
      refine ⟨pre.fresh names fresh.1 (known j M m),
        kernel j M m ▸ pre.translates.checked c, ?_, ?_⟩
      · rw [← kernel j M m]
        exact ok.close (dagger_renames aux k r) (fun _ => by simp [dagger, Erasable]) fam
      · rw [← runtimeWith_total, code, Option.isSome_map]
        exact some'
    have more : DefinesOver (present B aux k r).sig
        (present B aux k (.block Bl types :: r)).sig := by
      rw [present_block found]
      exact (present B aux k r).addBlock_defines (B := Bl.close (dagger aux k r)) totalName
        fun j M m => ⟨(chk.2 j M m).1, (chk.2 j M m).2.1⟩
    have other : ∀ p i j M, F.members[j]? = some M → aux p i ≠ Bl.first + j :=
      fun p i j M m e => names.unused p i (e ▸ known j M m)
    have whole' : Extension B (present B aux k (.block Bl types :: r)) := by
      rw [present_block found]
      exact .block pre.extension chk
    refine ⟨whole', fun {g d} here => ?_,
      pre.translates.block_stage more.extends found
        (fun j M m => dagger_total (check j M m).1.2)
        (fun j M m => kernel j M m ▸ (chk.2 j M m).2.1) fun j M m => ?_,
      fun g some' => ?_, fun p some' => ?_, fun p j some' le => ?_⟩
    · rw [present_block found] at here
      rcases (present B aux k r).addBlock_cases (B := Bl.close (dagger aux k r)) (F := F) totalName
          (fun j => (types j).close (dagger aux k r)) (g := g) with ⟨j, M, m, rfl⟩ | ⟨old, same⟩
      · rw [((present B aux k r).addBlock_new totalName (Bl.close (dagger aux k r)) _ m).1] at here
        cases here
        refine .inl ⟨types j, Bl.kernel j M, ?_, by rw [← kernel j M m]; rfl⟩
        rw [load_block found]
        exact ((load B r).addBlock_new (runtimeName r) Bl types m).1
      · rw [same] at here
        rcases pre.definitions here with ⟨A', t', old', e⟩ | right
        · refine .inl ⟨A', t', ?_, e⟩
          rw [load_block found]
          exact ((load B r).addBlock_old (B := Bl) (runtimeName r) types old).1.trans old'
        · exact .inr right
    · rw [present_block found, kernel j M m]
      exact ((present B aux k r).addBlock_new totalName (Bl.close (dagger aux k r)) _ m).1
    · rw [present_block found, load_block found]
      rw [load_block found] at some'
      rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
        ⟨j, M, m, rfl⟩ | ⟨old, same⟩
      · rw [((load B r).addBlock_new (runtimeName r) Bl types m).2]
        exact ((present B aux k r).addBlock_new totalName (Bl.close (dagger aux k r)) _ m).2.trans
          (code j M)
      · rw [((load B r).addBlock_old (B := Bl) (runtimeName r) types old).2,
          ((present B aux k r).addBlock_old (B := Bl.close (dagger aux k r)) totalName _ old).2]
        exact pre.total g (same ▸ some')
    · rw [present_block found, ((present B aux k r).addBlock_old (B := Bl.close (dagger aux k r))
        totalName _ (other p 0)).2]
      exact pre.witness p some'
    · rw [present_block found, ((present B aux k r).addBlock_old (B := Bl.close (dagger aux k r))
        totalName _ (other p (j + 1))).2]
      exact pre.body p j some' le
  | @partials r M wf nodup fresh check bodies ok ih =>
    have whole := WellFormed.partials wf nodup fresh check bodies ok
    have names' := names.tail whole
    have pre := ih names' fun f => settled (.there f)
    have lay := layers_presented pre wf names' nodup fresh check bodies ok k
    have fam : (present B aux k r).sig.families = (load B r).sig.families :=
      pre.defines.tables.1.trans (load_tables B r).1.symm
    have total : ∀ g, ((load B r).sig.definitions g).isSome → ∀ d ∈ M, ∀ i ≤ k, g ≠ aux d.name i :=
      fun g some' d _ i _ e => names'.unused d.name i (.inl (e ▸ some'))
    have old : ∀ p i, member M p = none → ∀ d ∈ M, ∀ j ≤ k, aux p i ≠ aux d.name j := by
      intro p i no d mem j _ e
      obtain ⟨rfl, _⟩ := names.injective e
      have := List.find?_eq_none.mp no d mem
      simp at this
    have tr := lay.translates (Nat.le_refl k) pre.translates wf pre.defines fresh check
    rw [step_top] at tr
    have agree : ∀ {t : Tm}, t.Uses (Known B r) (fun _ => True) →
        t.close (dagger aux k (.partials M :: r)) = t.close (dagger aux k r) := by
      intro t uses
      rw [← step_top]
      exact extend_agrees fresh _ uses
    refine ⟨lay.extension, fun {g d} found => ?_, tr,
      fun g some' => ?_, fun p some' => ?_, fun p j some' le => ?_⟩
    · by_cases here : ∃ d ∈ M, ∃ i ≤ k, g = aux d.name i
      · obtain ⟨d', mem, i, le, rfl⟩ := here
        have look := (lay.here i le d' mem).1
        have eq : some d = _ := found.symm.trans look
        cases eq
        obtain ⟨d'', e⟩ : ∃ d'', member M d'.name = some d'' := by
          cases e : member M d'.name with
          | some d'' => exact ⟨d'', rfl⟩
          | none => exact (by simpa using List.find?_eq_none.mp e d' mem)
        obtain ⟨mem'', same⟩ := member_mem e
        have look'' := (lay.here i le d'' mem'').1
        rw [same] at look''
        refine .inr ⟨d'.name, i, le, by simp [opaques, e], rfl, ?_⟩
        simp only [auxEntry, e]
        exact Option.some.inj (look.symm.trans look'')
      · have out := lay.old g fun d' mem i le e => here ⟨d', mem, i, le, e⟩
        rcases pre.definitions (out.1.symm.trans found) with
          ⟨A, t, look, e⟩ | ⟨p, i, le, some', e, eq⟩
        · obtain ⟨ua, ut⟩ := wf.closed.definitions look
          exact .inl ⟨A, t, look, by rw [agree ua, agree ut]; exact e⟩
        · have no := fresh_member fresh (.inr some')
          exact .inr ⟨p, i, le, by simp [opaques, no, some'], e,
            by simp only [auxEntry, no]; exact eq⟩
    · exact (lay.old g (total g some')).2.trans (pre.total g some')
    · cases e : member M p with
      | none =>
        simp only [witnessCode, e]
        refine (lay.old _ (old p 0 e)).2.trans (pre.witness p ?_)
        simpa [opaques, e] using some'
      | some d =>
        obtain ⟨mem, rfl⟩ := member_mem e
        simp only [witnessCode, e]
        exact (lay.here 0 (Nat.zero_le _) d mem).2.trans (sourceCode_dagger fam _)
    · cases e : member M p with
      | none =>
        have known : (opaques r p).isSome := by simpa [opaques, e] using some'
        simp only [partialCode, e]
        rw [stepDepth_cons fresh known]
        exact (lay.old _ (old p (j + 1) e)).2.trans (pre.body p j known le)
      | some d =>
        obtain ⟨mem, rfl⟩ := member_mem e
        simp only [partialCode, e]
        exact (lay.here (j + 1) le d mem).2.trans (sourceCode_step fam e (blockOf_le r) j _)
  | @fact r b budget steps unfoldings wf typed cb ok success ih =>
    have whole := WellFormed.fact wf typed cb ok success
    have pre := ih (names.tail whole) fun f => settled (.there f)
    exact ⟨pre.extension, pre.definitions, pre.translates.fact_stage
      (wf.formed.justify pre.defines.extends (settled .here)), pre.total, pre.witness, pre.body⟩

/-- the definitions of an ordered signature have bounded names. -/
theorem _root_.LambdaP.Full.Ordered.bounded {S : Signature} (h : Ordered S) :
    ∃ n, ∀ g, (S.definitions g).isSome → g < n := by
  induction h with
  | empty => exact ⟨0, fun _ no => by cases no⟩
  | family _ _ _ ih | operation _ _ _ ih | higher _ _ _ _ ih => exact ih
  | @define S g A body _ _ _ ih =>
    obtain ⟨n, small⟩ := ih
    refine ⟨max n (g + 1), fun g' some' => ?_⟩
    by_cases e : g' = g
    · omega
    · have := small g' (by simpa [Signature.define, insertAt, e] using some')
      omega

/-- a well-formed signature declares finitely many names. -/
theorem WellFormed.bounded {K : Calculus} (h : WellFormed K B r) :
    ∃ n, ∀ g, Known B r g → g < n := by
  induction h with
  | base formed =>
    obtain ⟨n, small⟩ := formed.pure.ordered.bounded
    exact ⟨n, fun g known => known.elim (small g) fun no => by cases no⟩
  | @total r g A t _ _ _ _ ih =>
    obtain ⟨n, small⟩ := ih
    refine ⟨max n (g + 1), fun g' known => ?_⟩
    by_cases e : g' = g
    · omega
    · have := small g' (known.imp (fun h => by
        simpa [load, Program.addTotal, Signature.define, insertAt, e] using h) id)
      omega
  | @block r Bl types F _ found _ ih =>
    obtain ⟨n, small⟩ := ih
    refine ⟨max n (Bl.first + F.members.length), fun g known => ?_⟩
    rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨_, same⟩
    · have := (List.getElem?_eq_some_iff.mp m).choose
      omega
    · have := small g (known.imp (fun h => by rw [load_block found, same] at h; exact h) id)
      omega
  | @partials r M _ _ _ _ _ _ ih =>
    obtain ⟨n, small⟩ := ih
    have bound : ∀ M : List Partial, ∃ m, ∀ d ∈ M, d.name < m := by
      intro M
      induction M with
      | nil => exact ⟨0, fun _ no => by cases no⟩
      | cons d M ih =>
        obtain ⟨m, h⟩ := ih
        refine ⟨max m (d.name + 1), fun d' mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := h d' mem
          omega
    obtain ⟨m, new⟩ := bound M
    refine ⟨max n m, fun g known => ?_⟩
    rcases known with h | h
    · have := small g (.inl h)
      omega
    · simp only [opaques, Option.isSome_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨d, e⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨mem, rfl⟩ := member_mem e
        have := new d mem
        omega
      · have := small g (.inr h)
        omega
  | fact _ _ _ _ _ ih => exact ih

/-- **auxiliary names exist** for every well-formed signature. -/
theorem WellFormed.auxiliary {K : Calculus} (h : WellFormed K B r) :
    ∃ aux, Auxiliary B r aux := by
  obtain ⟨n, small⟩ := h.bounded
  refine ⟨fun p j => n + code p j, fun e => ?_, fun p j known => ?_⟩
  · obtain ⟨a, b⟩ := code_inj (Nat.add_left_cancel e)
    exact ⟨a, b⟩
  · have := small _ known
    omega

end Stages

end LambdaP.Full
