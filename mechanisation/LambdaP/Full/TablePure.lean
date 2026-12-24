/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealTableReads
import LambdaP.Full.LiteralPure

/-!
# the pure theorem with tables over data

realisation of erasure and the theorem of the paper for programs whose tables read data, with
families of any shape elsewhere. two classes are covered, the two for which the model reads the
tables: every family unindexed, and every table declared before every indexed family. the
families may have parameters, dependent fields, omitted fields and recursive fields with binders.
-/

namespace LambdaP.Full

variable {P : Program} {R : Runtime} {b : Bool}

/-- **realisation of erasure for unindexed families**, with tables over any first order data. -/
theorem Pure.unindexed_realisation (pure : Pure P) (h : Unindexed P.sig) (R : Runtime) :
    Realisation P R :=
  have world : ModelWorld P.sig R := ⟨pure.ordered, pure.ordered.unindexedModel h R⟩
  pure.realisation_of_world ⟨world, fun runs =>
    world.primitive (Unindexed.tableReads pure.ordered h world.model) runs, pure.callable⟩

/-- **the pure theorem for unindexed families**, with tables over any first order data. -/
theorem Pure.pure_unindexed (pure : Pure P) (h : Unindexed P.sig) (R : Runtime) :
    PureTheorem P R :=
  pure.unindexed_pure h (pure.unindexed_realisation h R)

/-- **realisation of erasure when every table precedes every indexed family.** -/
theorem Pure.early_realisation (pure : Pure P) (d : Early P.sig b) (R : Runtime) :
    Realisation P R :=
  have world : ModelWorld P.sig R := ⟨pure.ordered, d.model R⟩
  pure.realisation_of_world ⟨world, fun runs =>
    world.primitive (d.tableReads world.model) runs, pure.callable⟩

/-- **the pure theorem when every table precedes every indexed family.** -/
theorem Pure.pure_early (pure : Pure P) (d : Early P.sig b) (R : Runtime) : PureTheorem P R :=
  d.pure (pure.early_realisation d R)

end LambdaP.Full
