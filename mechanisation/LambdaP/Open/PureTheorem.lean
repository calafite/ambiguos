/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Open.SubjectReduction
import LambdaP.Full.TablePure

/-!
# the theorem on the pure target, for every pure base

the closed model reads the arguments of a table when the prefix of the table reflects the index
equalities of the whole signature. every ordered prefix does. so the model, the kernel claims, the
realisation of erasure and adequacy hold for every pure program, with families, tables and
definitions in any order.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S : Signature} {P : Program} {R : Runtime}

/-- **the fundamental lemma of the closed model**, for every ordered signature. -/
theorem Ordered.model (sig : Ordered S) (R : Runtime) : Interprets S S R :=
  sig.modelOfReflection (fun prev ext => prev.reflects ext) R

/-- **consistency, disjoint constructors and canonicity** for every ordered signature. -/
theorem Ordered.kernel (sig : Ordered S) : PureKernel S :=
  Interprets.pureKernel (sig.model ⟨fun _ => none, fun _ _ => none, fun _ => .unit⟩)

/-- the closed model reads every table. -/
theorem Ordered.tableReads (sig : Ordered S) (R : Runtime) : TableReads S R := by
  intro o p found
  obtain ⟨U, prev, ext, check⟩ := sig.primitivePrefix found
  exact ⟨U, prev, ext, check, TreeWorld.trees ⟨prev, sig, ext,
    fun d => sig.model R (d.extend ext), ReflectsIndices.agreement (prev.reflects ext) R⟩ check⟩

/-- **realisation of erasure** for every pure program. -/
theorem Pure.realised (pure : Pure P) (R : Runtime) : Realisation P R :=
  have world : ModelWorld P.sig R := ⟨pure.ordered, pure.ordered.model R⟩
  pure.realisation_of_world ⟨world, fun runs =>
    world.primitive (pure.ordered.tableReads R) runs, pure.callable⟩

/-- **canonicity and adequacy of erasure**, the theorem of the paper on the pure target, for every
pure program. -/
theorem Pure.pureTheorem (pure : Pure P) (R : Runtime) : PureTheorem P R :=
  pure.pure_of_model (pure.ordered.model R) (pure.realised R)

end LambdaP.Full
