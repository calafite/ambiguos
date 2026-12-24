/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Staged
import LambdaP.Full.RealLiteral

/-!
# the pure theorem for every family

realisation of erasure is proved for every pure program whose tables take literals, and for every
pure program without tables. the families are arbitrary: any parameters and indices, any dependent
field types, any constructor results, omitted fields, and recursive fields with or without binders
(lazy naturals, trees with a function from a domain). the model of such a signature is
`Ordered.literalTablesModel`, so no hypothesis remains besides the shape of the tables.
-/

namespace LambdaP.Full

variable {P : Program} {R : Runtime}

/-- **realisation of erasure with tables on literals.** a successful run of a closed erased term
returns a realiser at the chosen meaning of its type, for every family. -/
theorem Pure.literal_realisation (pure : Pure P) (lit : LiteralTables P.sig) (R : Runtime) :
    Realisation P R :=
  pure.realisation_of_world
    ⟨⟨pure.ordered, pure.ordered.literalTablesModel lit R⟩,
      fun runs => Literal.reads pure.ordered
        ⟨pure.ordered, pure.ordered.literalTablesModel lit R⟩ lit runs, pure.callable⟩

/-- **the pure theorem for every family with tables on literals**: consistency, disjoint
constructors, canonicity at data types, and adequacy of erasure at every observation type and for
every decoding. no premise remains besides the shape of the tables. -/
theorem Pure.pure (pure : Pure P) (lit : LiteralTables P.sig) (R : Runtime) : PureTheorem P R :=
  pure.literalTables_pure lit (pure.literal_realisation lit R)

/-- the same theorem for every pure program without tables. -/
theorem Pure.pure_noPrimitives (pure : Pure P) (none : NoPrimitives P.sig) (R : Runtime) :
    PureTheorem P R :=
  pure.pure none.literal R

end LambdaP.Full
