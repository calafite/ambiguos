/-
author: Walter Linhares
created: 2026-12-27
modified: 2026-12-27

the parts of the chart facts of smale6: the inverse, which holds the loop, and the sort, which the kernel does not compute.
-/

import Depths
import Lean6.Special.Comp.K4.C4.Check

open Lean6.Special.Comp.GB

set_option Elab.async false
set_option maxRecDepth 100000

/-- an inverse modulo the smaller prime. it is no theorem of the package and is not counted. -/
theorem Probe.inverse : 5 * inv 32003 5 % 32003 = 1 := by native_decide

/-- an inverse modulo the larger prime. it is not counted. -/
theorem Probe.inverseLarge : 5 * inv 1073741789 5 % 1073741789 = 1 := by native_decide

#depths Probe.inverse 15 16
#depths Probe.inverseLarge 30 31

/-- the kernel is expected to fail here, on two entries and without any loop. -/
example : [2, 1].mergeSort (fun first second => decide (first ≤ second)) = [1, 2] := by decide +kernel
