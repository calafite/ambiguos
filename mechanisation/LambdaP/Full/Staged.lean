/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Adequacy

/-!
# which declaration orders the fundamental lemma covers

the tree condition of an atomic table is the only place where the fundamental lemma needs more
than the declarations themselves. it reads a related element as a canonical tree typed in the
prefix of the table, and for a family with indices it needs a conversion between closed index
tuples of that prefix which the model gives only in the ambient signature. this file records the
orders for which the lemma is proved with no hypothesis:

* every family unindexed, in any order of families, tables and definitions (`unindexedModel`);
* every table has only literal arguments, with arbitrary indexed families and definitions in any
  order (here). this includes no table at all;
* every table is declared before every indexed family, with arbitrary tables over unindexed data
  and definitions in any order (here, `Early`).

a table over data after an indexed family needs the reflection of closed index conversions from the
ambient signature to the prefix of the table (`ReflectsIndices`). it is proved for every ordered
prefix in `Open/SubjectReduction.lean`, and `Open/PureTheorem.lean` gives the lemma in every order.
-/

namespace LambdaP.Full

variable {S : Signature} {P : Program} {R : Runtime}

/-- a signature with no atomic table. -/
def NoPrimitives (S : Signature) : Prop := ∀ o, S.primitives o = none

/-- every atomic table takes literal arguments only. the result type may depend on them. -/
def LiteralTables (S : Signature) : Prop :=
  ∀ {o p}, S.primitives o = some p → ∀ A ∈ p.args, A = .litTy

/-- no table at all is a table with literal arguments only. -/
theorem NoPrimitives.literal (h : NoPrimitives S) : LiteralTables S := by
  intro o p found
  rw [h o] at found
  cases found

/-- **the fundamental lemma for tables on literals**: arbitrary families, with parameters,
indices, omitted fields and functional children, arbitrary definitions, and atomic tables whose
arguments are literals, in any order. the tree condition of such a table needs no reading of
data, so no index conversion is needed. -/
theorem Ordered.literalTablesModel (sig : Ordered S) (h : LiteralTables S) (R : Runtime) :
    Interprets S S R := by
  refine sig.interprets fun {V o p} _ ext ih found check => ?_
  refine check.readLiterals ext ih ?_
  intro before A after shape
  have mem : A ∈ p.args := by rw [shape]; simp
  rw [h found A mem]
  exact .reflexive .litTy

/-- consistency, disjoint constructors and canonicity at data types for tables on literals. -/
theorem Ordered.literalTablesKernel (sig : Ordered S) (h : LiteralTables S) (R : Runtime) :
    PureKernel S :=
  Interprets.pureKernel (sig.literalTablesModel h R)

/-- the fundamental lemma without atomic tables. -/
theorem Ordered.noPrimitivesModel (sig : Ordered S) (h : NoPrimitives S) (R : Runtime) :
    Interprets S S R :=
  sig.literalTablesModel h.literal R

/-- consistency, disjoint constructors and canonicity at data types without atomic tables. -/
theorem Ordered.noPrimitivesKernel (sig : Ordered S) (h : NoPrimitives S) (R : Runtime) :
    PureKernel S :=
  Interprets.pureKernel (sig.noPrimitivesModel h R)

/-- adequacy of erasure for tables on literals, given the realisation of erasure. -/
theorem Ordered.literalTables_adequate (sig : Ordered P.sig) (h : LiteralTables P.sig)
    (real : Realisation P R) : Adequate P R :=
  sig.adequate_of_model (sig.literalTablesModel h R) real

/-- the theorem of the paper for tables on literals, given the realisation of erasure. -/
theorem Ordered.literalTables_pure (sig : Ordered P.sig) (h : LiteralTables P.sig)
    (real : Realisation P R) : PureTheorem P R :=
  ⟨sig.literalTablesKernel h R, sig.literalTables_adequate h real⟩

/-- adequacy of erasure without atomic tables, given the realisation of erasure. -/
theorem Ordered.noPrimitives_adequate (sig : Ordered P.sig) (h : NoPrimitives P.sig)
    (real : Realisation P R) : Adequate P R :=
  sig.adequate_of_model (sig.noPrimitivesModel h R) real

/-- the theorem of the paper without atomic tables, given the realisation of erasure. -/
theorem Ordered.noPrimitives_pure (sig : Ordered P.sig) (h : NoPrimitives P.sig)
    (real : Realisation P R) : PureTheorem P R :=
  ⟨sig.noPrimitivesKernel h R, sig.noPrimitives_adequate h real⟩

/-- declarations in an order where every table precedes every indexed family. the flag says
whether an indexed family has been declared. a table needs the flag to be off, so the prefix of a
table has no indexed family. every other declaration is unrestricted and checked as in `Ordered`. -/
inductive Early : Signature → Bool → Prop where
  | empty : Early .empty false
  | family {S f F b} : Early S b → S.families f = none → F.Checked S →
      (∀ M ∈ F.members, M.indices = []) → Early (S.family f F) b
  | indexed {S f F b} : Early S b → S.families f = none → F.Checked S →
      Early (S.family f F) true
  | operation {S o p} : Early S false → S.primitives o = none → p.Checked S →
      Early (S.operation o p) false
  | define {S g A body b} : Early S b → S.definitions g = none → DefinitionChecked S A body →
      Early (S.define g A body) b
  | higher {S g ks A body b} : Early S b → S.operations g = none →
      S.definitions g = some (A, body) → (methodBody ks body).isSome = true →
      Early (S.callable g ks) b

/-- an early signature is ordered. -/
theorem Early.ordered {b} (h : Early S b) : Ordered S := by
  induction h with
  | empty => exact .empty
  | family _ fresh check _ ih => exact .family ih fresh check
  | indexed _ fresh check ih => exact .family ih fresh check
  | operation _ fresh check ih => exact .operation ih fresh check
  | define _ fresh check ih => exact .define ih fresh check
  | higher _ fresh found binders ih => exact .higher ih fresh found binders

/-- while the flag is off every family is unindexed. -/
theorem Early.unindexed (h : Early S false) : Unindexed S := by
  generalize hb : false = b at h
  induction h with
  | empty =>
    intro f F found
    cases found
  | family _ fresh _ flat ih =>
    intro g G found M mem
    simp only [Signature.family, insertAt] at found
    split at found
    · cases found
      exact flat M mem
    · exact ih hb found M mem
  | indexed => cases hb
  | operation _ _ _ ih => exact ih rfl
  | define _ _ _ ih => exact ih hb
  | higher _ _ _ _ ih => exact ih hb

/-- the induction over an early signature: the prefix of each table has no indexed family, so the
reflection of closed index conversions is empty. -/
theorem Early.operations {U b} (d : Early U b) (sig : Ordered S) (ext : Extends U S) :
    Operations U S R := by
  induction d with
  | empty => exact .empty
  | @define V g A body b prev fresh check ih =>
    exact (ih ((Extends.define A body fresh).trans ext)).define
  | higher _ fresh _ _ ih => exact (ih ((Extends.higher _ fresh).trans ext)).higher
  | @family V f F b prev fresh check flat ih =>
    have e := (Extends.family F fresh).trans ext
    have ops := ih e
    have found : S.families f = some F := ext.families (by simp [Signature.family, insertAt])
    exact ops.addFamily (check.model sig e (ops.interprets sig e) found)
  | @indexed V f F b prev fresh check ih =>
    have e := (Extends.family F fresh).trans ext
    have ops := ih e
    have found : S.families f = some F := ext.families (by simp [Signature.family, insertAt])
    exact ops.addFamily (check.model sig e (ops.interprets sig e) found)
  | @operation V o p prev fresh check ih =>
    have e := (Extends.operation p fresh).trans ext
    have ops := ih e
    have found : S.primitives o = some p := ext.primitives (by simp [Signature.operation, insertAt])
    have sem : Interprets V S R := ops.interprets sig e
    have reflect : ReflectsIndices V S := by
      intro f F j M p ix iy found mem _ left right _
      rw [prev.unindexed found M (List.mem_of_getElem? mem)] at left right ⊢
      rw [left.fields_nil, right.fields_nil]
      exact .nilEq
    exact ops.addPrimitive (check.model e sem found
      (TreeWorld.trees ⟨prev.ordered, sig, e, sem, reflect.agreement R⟩ check))

/-- **the fundamental lemma when every table precedes every indexed family**: tables over any
unindexed data, with parameters, nested data and functional fields, and indexed families after
the last table. -/
theorem Early.model {b} (d : Early S b) (R : Runtime) : Interprets S S R :=
  Operations.interprets (d.operations d.ordered (.refl S)) d.ordered (.refl S)

/-- consistency, disjoint constructors and canonicity at data types for an early signature. -/
theorem Early.kernel {b} (d : Early S b) (R : Runtime) : PureKernel S :=
  Interprets.pureKernel (d.model R)

/-- the theorem of the paper for an early program, given the realisation of erasure. -/
theorem Early.pure {b} (d : Early P.sig b) (real : Realisation P R) : PureTheorem P R :=
  ⟨d.kernel R, d.ordered.adequate_of_model (d.model R) real⟩

/-- **the theorem of the paper for a pure program with a model**, with the realisation lemma as
the one premise. -/
theorem Pure.pure_of_model (pure : Pure P) (model : Interprets P.sig P.sig R)
    (real : Realisation P R) : PureTheorem P R :=
  ⟨Interprets.pureKernel model, pure.ordered.adequate_of_model model real⟩

/-- the theorem of the paper for a pure program whose families are unindexed. -/
theorem Pure.unindexed_pure (pure : Pure P) (h : Unindexed P.sig) (real : Realisation P R) :
    PureTheorem P R :=
  pure.ordered.unindexed_pure h real

/-- the theorem of the paper for a pure program whose tables take literals only. -/
theorem Pure.literalTables_pure (pure : Pure P) (h : LiteralTables P.sig)
    (real : Realisation P R) : PureTheorem P R :=
  pure.ordered.literalTables_pure h real

/-- the new adequacy theorem contains the plain one: for a plain program the realisation lemma is
proved, so adequacy holds with no premise. -/
theorem Pure.plain_adequate (pure : Pure P) (plain : ∀ f F, P.sig.families f = some F → F.Plain)
    (R : Runtime) : Adequate P R :=
  pure.ordered.adequate_of_model (pure.ordered.plainModel plain R) (pure.realisation plain R)

end LambdaP.Full
