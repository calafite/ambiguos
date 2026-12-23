/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Staged
import LambdaP.Full.RealLiteral

/-!
# the pure theorem for direct families

a direct family has no parameters and no indices, closed field types, recursive fields without
binders and any mark on a field. realisation of erasure is proved for every pure program whose
families are direct, given a reading of its tables. tables whose arguments are literals are read
without any hypothesis, and so are signatures without tables. the model of such a signature is
`Ordered.literalTablesModel`, so no hypothesis remains.
-/

namespace LambdaP.Full

variable {P : Program} {R : Runtime}

/-- **realisation of erasure for direct programs with tables on literals.** a successful run of a
closed erased term returns a realiser at the chosen meaning of its type. omitted fields, closed
dependent field types and recursive fields are all allowed. -/
theorem Pure.direct_realisation (pure : Pure P)
    (direct : ∀ f F, P.sig.families f = some F → F.Direct) (lit : LiteralTables P.sig)
    (R : Runtime) : Realisation P R :=
  pure.realisation_of_world
    ⟨⟨pure.ordered, pure.ordered.literalTablesModel lit R, direct⟩,
      fun runs => Literal.reads pure.ordered
        ⟨pure.ordered, pure.ordered.literalTablesModel lit R, direct⟩ lit runs⟩

/-- **the pure theorem for direct programs with tables on literals**: consistency, disjoint
constructors, canonicity at data types, and adequacy of erasure at every observation type and
for every decoding. no premise remains besides the shape of the families and of the tables. -/
theorem Pure.direct_pure (pure : Pure P)
    (direct : ∀ f F, P.sig.families f = some F → F.Direct) (lit : LiteralTables P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.literalTables_pure lit (pure.direct_realisation direct lit R)

/-- the same theorem for direct programs without tables. -/
theorem Pure.direct_pure_noPrimitives (pure : Pure P)
    (direct : ∀ f F, P.sig.families f = some F → F.Direct) (none : NoPrimitives P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.direct_pure direct none.literal R

end LambdaP.Full
