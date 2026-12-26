/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Certify

/-!
# larger certificates

kernel primitives behind `Float`, strings, arrays and large numbers, a deep
unrolling, a long orbit and a higher-order partial search.
-/

namespace LambdaP.CertifyStress

theorem floats : ((2.0 : Float) * 2.0 == 4.0) = true := by native_decide

theorem strings : ("abc" ++ "def").length = 6 := by native_decide

theorem arrays : ((List.range 200).toArray.foldl (· + ·) 0) = 19900 := by native_decide

#certify floats strings arrays

/-- the number of steps of a collatz orbit. -/
partial def collatz (n steps : Nat) : Nat :=
  if n ≤ 1 then steps else collatz (if n % 2 = 0 then n / 2 else 3 * n + 1) (steps + 1)

theorem long_run : collatz 27 0 = 111 := by native_decide

#certify_translation long_run 1024

/-- counts down to zero. -/
partial def down (n : Nat) : Nat := if n = 0 then 0 else down (n - 1)

theorem deep : down 3000 = 0 := by native_decide

#certify_translation deep 4096

/-- the least number from `n` which satisfies the test. -/
partial def search (p : Nat → Bool) (n : Nat) : Nat := if p n then n else search p (n + 1)

theorem higher : search (fun m => m * m > 50) 0 = 8 := by native_decide

#certify_translation higher

end LambdaP.CertifyStress
