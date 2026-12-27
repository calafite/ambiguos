/-
author: Walter Linhares
created: 2026-12-27
modified: 2026-12-27

the insertion orders of smale6, and a weaker fact stated here which shows that the loop itself is passed.
-/

import Depths
import L6Check.F2S.Order

set_option Elab.async false
set_option maxRecDepth 100000

/-- the length of each order, without its entries. it is no theorem of the package and is not counted. -/
theorem Probe.lengths : ∀ k < 191, (L6.F2S.order (L6.F2.diagOf k)).length = 6 := by native_decide

#depths Probe.lengths 5 6
#depths L6.F2S.Checks.f2s_order 5 6
