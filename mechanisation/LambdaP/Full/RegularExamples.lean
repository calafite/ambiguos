/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Presupposition
import LambdaP.Full.Tables

/-!
# instances of presupposition
-/

namespace LambdaP.Full.Computation

/-- the kernel prefix with just the natural numbers. -/
theorem ordered : Ordered S := .family .empty rfl (checked _)

/-- the type of the elimination at an open major premise is formed. -/
theorem open_result : IsType S [D] (.app true motive (.var 0)) :=
  (elimination (Γ := [D]) (t := .var 0) (.var .here)).regular ordered (.cons .nil (ty _))

/-- the recursive computation has two typed endpoints. -/
theorem computation_typed :
    Judg S [] (.typed (test (successor z)) .litTy) ∧
    Judg S [] (.typed (.app true (.app true step z) (test z)) .litTy) ∧
    IsType S [] .litTy :=
  iota.endpoints ordered .nil

/-- a different motive computing to the first one. -/
abbrev alternate : Tm := .letE true (.pi true D (.sort 0)) motive (.var 0)

/-- changing a motive changes the base over which the methods are typed. -/
theorem changed_motive : Judg S [] (.equal (test z)
    (.elim 0 0 .nil (.cons alternate .nil) block.methods .nil z)
    (.app true motive z)) := by
  have eq : Judg S [] (.equal motive alternate (.pi true D (.sort 0))) :=
    .symm (.zeta (B := .pi true D (.sort 0)) (.pi (ty _) .sort)
      (.lam (ty _) .sort .litTy) (.var .here))
  have steph : Judg S [] (.typed step (.pi true D
      (.pi true (.app true motive (.var 0)) (.app true motive (successor (.var 1)))))) :=
    .conv (step_type _) (.piCong (.reflexive (ty _)) (.piCong
      (.symm (at_motive (.var .here))) (.symm (at_motive (succ (.var (.there .here)))))))
  exact .elimCong (F := naturals) (l := 0) (motive := motive) rfl rfl rfl .nilEq
    (.consEq eq .nilEq)
    (.consEq (.reflexive (.conv .lit (.symm (at_motive (zero _)))))
      (.consEq (.reflexive steph) .nilEq)) .nilEq (.reflexive (zero _))

/-- the second elimination has the type given by the original motive. -/
theorem changed_motive_typed : Judg S []
    (.typed (.elim 0 0 .nil (.cons alternate .nil) block.methods .nil z)
      (.app true motive z)) :=
  (changed_motive.endpoints ordered .nil).2.1

/-- the full program including the structural block is ordered. -/
theorem block_ordered : Ordered program.sig := pure_program.ordered

end LambdaP.Full.Computation

namespace LambdaP.Full.Examples

/-- a method for a functional field, including its induction hypothesis. -/
theorem functional_method :
    IsType signature (motiveCtx 1 lazyFamily 0)
      (methodType 1 lazyFamily 0 1 ⟨[.recursive true [(true, unitType)] 0 .nil], .nil⟩) :=
  (lazy_checked rfl).method rfl rfl rfl 0

end LambdaP.Full.Examples

namespace LambdaP.Full.Tables

/-- the primitive rule also supplies a well formed result type. -/
theorem result_typed : IsType program.sig [] .litTy :=
  ((kernel 3).endpoints pure_program.ordered .nil).2.2

end LambdaP.Full.Tables
