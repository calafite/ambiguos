/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Staged
import LambdaP.Full.RealLiteral

/-!
# the pure theorem for flat families

a flat family has recursive fields without binders. it may have any parameters and indices, any
dependent field types, any constructor results and any mark on a field. realisation of erasure is
proved for every pure program whose families are flat, given a reading of its tables. tables whose
arguments are literals are read without any hypothesis, and so are signatures without tables. the
model of such a signature is `Ordered.literalTablesModel`, so no hypothesis remains. shallow
families (no indices) and direct families (also no parameters) are special cases.
-/

namespace LambdaP.Full

variable {P : Program} {R : Runtime}

/-- **realisation of erasure for flat programs with tables on literals.** a successful run of a
closed erased term returns a realiser at the chosen meaning of its type. omitted fields,
parameters, indices, dependent field types and recursive fields without binders are all allowed. -/
theorem Pure.flat_realisation (pure : Pure P)
    (flat : ∀ f F, P.sig.families f = some F → F.Flat) (lit : LiteralTables P.sig)
    (R : Runtime) : Realisation P R :=
  pure.realisation_of_world
    ⟨⟨pure.ordered, pure.ordered.literalTablesModel lit R, flat⟩,
      fun runs => Literal.reads pure.ordered
        ⟨pure.ordered, pure.ordered.literalTablesModel lit R, flat⟩ lit runs⟩

/-- **the pure theorem for flat programs with tables on literals**: consistency, disjoint
constructors, canonicity at data types, and adequacy of erasure at every observation type and for
every decoding. no premise remains besides the shape of the families and of the tables. -/
theorem Pure.flat_pure (pure : Pure P)
    (flat : ∀ f F, P.sig.families f = some F → F.Flat) (lit : LiteralTables P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.literalTables_pure lit (pure.flat_realisation flat lit R)

/-- the same theorem for flat programs without tables. -/
theorem Pure.flat_pure_noPrimitives (pure : Pure P)
    (flat : ∀ f F, P.sig.families f = some F → F.Flat) (none : NoPrimitives P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.flat_pure flat none.literal R

/-- realisation for shallow programs with tables on literals. -/
theorem Pure.shallow_realisation (pure : Pure P)
    (shallow : ∀ f F, P.sig.families f = some F → F.Shallow) (lit : LiteralTables P.sig)
    (R : Runtime) : Realisation P R :=
  pure.flat_realisation (fun f F h => (shallow f F h).flat) lit R

/-- the pure theorem for shallow programs with tables on literals. -/
theorem Pure.shallow_pure (pure : Pure P)
    (shallow : ∀ f F, P.sig.families f = some F → F.Shallow) (lit : LiteralTables P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.flat_pure (fun f F h => (shallow f F h).flat) lit R

/-- the same theorem for shallow programs without tables. -/
theorem Pure.shallow_pure_noPrimitives (pure : Pure P)
    (shallow : ∀ f F, P.sig.families f = some F → F.Shallow) (none : NoPrimitives P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.shallow_pure shallow none.literal R

/-- realisation for direct programs with tables on literals. -/
theorem Pure.direct_realisation (pure : Pure P)
    (direct : ∀ f F, P.sig.families f = some F → F.Direct) (lit : LiteralTables P.sig)
    (R : Runtime) : Realisation P R :=
  pure.shallow_realisation (fun f F h => (direct f F h).shallow) lit R

/-- the pure theorem for direct programs with tables on literals. -/
theorem Pure.direct_pure (pure : Pure P)
    (direct : ∀ f F, P.sig.families f = some F → F.Direct) (lit : LiteralTables P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.shallow_pure (fun f F h => (direct f F h).shallow) lit R

/-- the same theorem for direct programs without tables. -/
theorem Pure.direct_pure_noPrimitives (pure : Pure P)
    (direct : ∀ f F, P.sig.families f = some F → F.Direct) (none : NoPrimitives P.sig)
    (R : Runtime) : PureTheorem P R :=
  pure.direct_pure direct none.literal R

end LambdaP.Full
