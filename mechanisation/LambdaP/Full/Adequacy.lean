/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Readback
import LambdaP.Full.TreeTables

/-!
# adequacy of erasure at every observation type

the readback of a runtime value is proved for every ordered signature with a model. so adequacy
of erasure follows from the realisation of erasure for every program, at every observation type
and for any decoding. the model exists unconditionally for unindexed signatures. realisation of
erasure is proved only for plain programs, so the closed theorem needs it as a premise outside the
plain case.
-/

namespace LambdaP.Full

variable {P : Program} {R : Runtime}

/-- an observation type of the paper is an observation type at a closed instance. -/
theorem Observation.obs {S : Signature} {A : Tm} (h : Observation S A) : Obs S A :=
  ⟨[], A, Tm.var, .nil, SubTyped.empty, h.2, Tm.subst_var A⟩

/-- **adequacy of erasure for any program with a model, given the realisation of erasure.** a
closed erasable term at an observation type, whose erasure runs to a value, is convertible to
every decoding of the value. the family may have parameters, indices, omitted fields and mutual
members. -/
theorem Ordered.adequate_of_model (sig : Ordered P.sig) (model : Interprets P.sig P.sig R)
    (real : Realisation P R) : Adequate P R := by
  intro hR A u v e steps unfoldings obs ty erasable he ev quote dec
  have rl : Real P.sig R A u v := real hR ty erasable he ev
  obtain ⟨T, tree, tT, eT, rT⟩ := model.readback sig obs.obs ty rl
  exact .trans eT (.symm (dec T v tree tT rT))

/-- **adequacy of erasure for unindexed programs**, given the realisation of erasure. -/
theorem Ordered.unindexed_adequate (sig : Ordered P.sig) (h : Unindexed P.sig)
    (real : Realisation P R) : Adequate P R :=
  sig.adequate_of_model (sig.unindexedModel h R) real

/-- **the theorem of the paper for unindexed programs**, given the realisation of erasure. -/
theorem Ordered.unindexed_pure (sig : Ordered P.sig) (h : Unindexed P.sig)
    (real : Realisation P R) : PureTheorem P R :=
  ⟨sig.unindexedKernel h R, sig.unindexed_adequate h real⟩

end LambdaP.Full
