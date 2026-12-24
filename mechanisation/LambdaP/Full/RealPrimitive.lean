/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealTrees

/-!
# successful runtime restrictions of atomic tables
-/

namespace LambdaP.Full

variable {U S : Signature} {P : Program} {R : Runtime} {o i : Nat} {p : Primitive}
  {a : Tm} {v w : Val} {Γ : Ctx}

/-- recover the prefix that checked an atomic table. -/
theorem Ordered.primitivePrefix (h : Ordered S) (found : S.primitives o = some p) :
    ∃ U, Ordered U ∧ Extends U S ∧ p.Checked U := by
  induction h with
  | empty => cases found
  | family _ fresh _ ih =>
    obtain ⟨U, prev, ext, check⟩ := ih found
    exact ⟨U, prev, ext.trans (.family _ fresh), check⟩
  | define _ fresh _ ih =>
    obtain ⟨U, prev, ext, check⟩ := ih found
    exact ⟨U, prev, ext.trans (.define _ _ fresh), check⟩
  | higher _ fresh _ _ ih =>
    obtain ⟨U, prev, ext, check⟩ := ih found
    exact ⟨U, prev, ext.trans (.higher _ fresh), check⟩
  | operation prev fresh check ih =>
    change insertAt _ _ _ _ = _ at found
    unfold insertAt at found
    split at found
    · cases found; exact ⟨_, prev, .operation _ fresh, check⟩
    · obtain ⟨U, earlier, ext, ok⟩ := ih found
      exact ⟨U, earlier, ext.trans (.operation _ fresh), ok⟩

/-- a successful entry agrees with the typed equation, with the result
transported along the entire argument spine. -/
theorem PlainWorld.primitive (world : PlainWorld P.sig R) (runs : P.Runs R)
    (found : P.sig.primitives o = some p) (args : Values P.sig R (bound p.args) blank a v)
    (entry : R.delta o v = some w) :
    Real P.sig R (p.result.instSpine a) (.prim o a) w := by
  obtain ⟨U, prev, ext, check⟩ := world.sig.primitivePrefix found
  obtain ⟨raw, out, key, lookup, tree⟩ := runs.primitives o p found v w entry
  obtain ⟨z, _, rep, fields, ty, _⟩ := check.representative key lookup
  have plain := fun f F e => world.plain f F (ext.families e)
  have typed := fields.extend ext
  have read := args.read world ext (check.plainArgs prev plain) .empty
  have input := (typed.treeTest world rfl _ (rep.extend ext)).1
  rw [input] at read
  obtain ⟨_, result⟩ := check.result.1
  have res := result.extend ext
  have conv := res.functional args.typed.arguments read.argumentsEq
  have table := (key.lookup (rep.extend ext) p).symm.trans lookup
  have eq := Judg.primCompute found table rep.closed.1 tree.closed.1 typed.isSpine typed res
    (ty.extend ext)
  have real := ((ty.extend ext).treeTest world rfl _ tree).2
  exact (real.convert world.model (.symm conv)).equal world.model
    (.symm (.trans (.primCong found read res) (.convEq eq (.symm conv))))

/-- a successful table lookup at realised arguments realises the primitive application. this is
the only property of atomic tables which the realisation of erasure needs. -/
def PrimitiveReads (P : Program) (R : Runtime) : Prop :=
  ∀ {o p a v w}, P.sig.primitives o = some p → Values P.sig R (bound p.args) blank a v →
    R.delta o v = some w → Real P.sig R (p.result.instSpine a) (.prim o a) w

/-- the kernel and model facts, the reading of tables and the shape of the code of the higher-order
primitives, for a program with a model. -/
structure RealWorld (P : Program) (R : Runtime) : Prop extends ModelWorld P.sig R where
  /-- a runtime which runs the program reads each table at realised arguments. -/
  prims : P.Runs R → PrimitiveReads P R
  /-- the code of a definition which can be called abstracts its retained arguments. -/
  calls : P.Callable

/-- plain programs read their tables through the canonical trees of plain data. -/
theorem PlainWorld.reads (world : PlainWorld P.sig R) (runs : P.Runs R) : PrimitiveReads P R :=
  fun found args entry => world.primitive runs found args entry

/-- runtime primitive application is sound on every retained entry. -/
theorem RealTerm.prim (reads : PrimitiveReads P R)
    (found : P.sig.primitives o = some p) (shape : a.IsSpine)
    (args : RealFields U P.sig R Γ a (bound p.args) blank) :
    RealTerm U P.sig R Γ (.prim o a) (p.result.instSpine a) := by
  intro σ ρ env e sub supply er _ _ _ run
  rw [eraseWith] at er
  obtain ⟨_, code, rfl⟩ := unaryCode er
  cases run with
  | prim input _ hit =>
    rw [instSpine_subst _ _ _ shape]
    exact reads found (args.tuple sub supply code input) hit

end LambdaP.Full
