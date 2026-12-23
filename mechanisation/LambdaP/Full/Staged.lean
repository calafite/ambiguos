/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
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
  order (here). this includes no table at all.

the remaining class, indexed families together with tables, needs the reflection of closed
index conversions from the ambient signature to the prefix of each table (`ReflectsIndices`). a
signature obtained from the prefix by definitions alone does not supply it, because the ambient
signature also contains the table itself.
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
