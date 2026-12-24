/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealSpineUnique
import LambdaP.Full.RealPrimitive
import LambdaP.Full.Staged

/-!
# realisation of tables over data, for families of any shape

a table reads first order data. the model reads the tree of the arguments of a table through its
prefix (`Primitive.Reads`). here the runtime reads the same table: the tuple which realises the
arguments of a call is the tuple of a canonical spelling of the arguments, because two realisers
of convertible first order terms agree (`Values.unique`). the entry of the runtime table is then
the entry of the kernel table at that spelling, and the answer is realised by its canonical tree.
no family is required to be plain: parameters, indices, dependent fields and omitted fields are
allowed in the families which the tables do not mention, and parameters and dependent fields in
those which they mention.
-/

namespace LambdaP.Full

variable {S U : Signature} {P : Program} {R : Runtime} {o : Nat} {p : Primitive}

/-- every table has a prefix which checks it and at which the model reads its arguments. -/
def TableReads (S : Signature) (R : Runtime) : Prop :=
  ∀ {o p}, S.primitives o = some p →
    ∃ U, Ordered U ∧ Extends U S ∧ p.Checked U ∧ p.Reads U S R

/-- **a runtime which runs the program reads each table at realised arguments**, when the model
reads the table. the realised arguments of a call have the runtime tuple of a canonical spelling,
which selects the entry of the table. -/
theorem ModelWorld.primitive (world : ModelWorld P.sig R) (tables : TableReads P.sig R)
    (runs : P.Runs R) : PrimitiveReads P R := by
  intro o p a v w found args entry
  obtain ⟨U, prev, ext, check, reads⟩ := tables found
  have model : Interprets P.sig P.sig R := world.model
  have inU : Interprets U P.sig R := fun d => model (d.extend ext)
  have rel0 : SpineAt P.sig R (bound p.args) blank a a a := model.fields args.typed
  obtain ⟨t, u, v', w₀, tree, dt, left, right, hu, hv, compare⟩ := reads rel0
  have spine : SpineAt P.sig R (bound p.args) blank a a t := compare t tree dt
  have treeS : Canonical P.sig true t w₀ := tree.extend ext
  have valsT : Values P.sig R (bound p.args) blank t w₀ :=
    (dt.extend ext).realTree world rfl w₀ treeS
  obtain rfl : v = w₀ :=
    Values.unique world.sig model (ObsArgs.ofFirstOrder check.args ext) .nil .empty .empty .empty
      args valsT spine.second
  obtain ⟨key, out, keyTree, lookup, outTree⟩ := runs.primitives o p found v w entry
  have entry' : p.lookup t = some out := (treeS.lookup keyTree p).trans lookup
  obtain ⟨z, w₁, rep, dz, d, hw⟩ := check.representative tree entry'
  have rel := compare z rep dz
  obtain ⟨i, types⟩ := check.results ext inU rel
  have eq := check.equation ext found ((rep.lookup tree p).trans entry') dz d rep.closed.1
    hw.closed.1 rel0 rel
  have realOut : Real P.sig R (p.result.instSpine z) out w :=
    (d.extend ext).realTree world rfl w outTree
  exact (realOut.cast types.symm).equal model (.symm eq)

/-- the prefix of a table of an early signature is early with no indexed family. -/
theorem Early.primitivePrefix {b} (d : Early S b) (found : S.primitives o = some p) :
    ∃ U, Early U false ∧ Extends U S ∧ p.Checked U := by
  induction d with
  | empty => cases found
  | family prev fresh check _ ih =>
    obtain ⟨U, early, ext, ok⟩ := ih found
    exact ⟨U, early, ext.trans (.family _ fresh), ok⟩
  | indexed prev fresh check ih =>
    obtain ⟨U, early, ext, ok⟩ := ih found
    exact ⟨U, early, ext.trans (.family _ fresh), ok⟩
  | define prev fresh check ih =>
    obtain ⟨U, early, ext, ok⟩ := ih found
    exact ⟨U, early, ext.trans (.define _ _ fresh), ok⟩
  | higher prev fresh _ _ ih =>
    obtain ⟨U, early, ext, ok⟩ := ih found
    exact ⟨U, early, ext.trans (.higher _ fresh), ok⟩
  | operation prev fresh check ih =>
    change insertAt _ _ _ _ = _ at found
    unfold insertAt at found
    split at found
    · cases found; exact ⟨_, prev, .operation _ fresh, check⟩
    · obtain ⟨U, early, ext, ok⟩ := ih found
      exact ⟨U, early, ext.trans (.operation _ fresh), ok⟩

/-- an unindexed prefix reflects closed index conversions in every ambient signature. -/
theorem Unindexed.reflectsPrefix (h : Unindexed U) : ReflectsIndices U S := by
  intro f F j M p ix iy found mem _ left right _
  rw [h found M (List.mem_of_getElem? mem)] at left right ⊢
  rw [left.fields_nil, right.fields_nil]
  exact .nilEq

/-- **the model reads the tables of an unindexed signature.** -/
theorem Unindexed.tableReads (sig : Ordered S) (h : Unindexed S) (model : Interprets S S R) :
    TableReads S R := by
  intro o p found
  obtain ⟨U, prev, ext, check⟩ := sig.primitivePrefix found
  exact ⟨U, prev, ext, check, TreeWorld.trees ⟨prev, sig, ext, fun d => model (d.extend ext),
    ReflectsIndices.agreement (h.reflects ext) R⟩ check⟩

/-- **the model reads the tables of an early signature**: every table precedes every indexed
family. -/
theorem Early.tableReads {b} (d : Early S b) (model : Interprets S S R) : TableReads S R := by
  intro o p found
  obtain ⟨U, early, ext, check⟩ := d.primitivePrefix found
  have un : Unindexed U := early.unindexed
  exact ⟨U, early.ordered, ext, check, TreeWorld.trees ⟨early.ordered, d.ordered, ext,
    fun e => model (e.extend ext), ReflectsIndices.agreement (Unindexed.reflectsPrefix (S := S) un) R⟩
    check⟩

end LambdaP.Full
