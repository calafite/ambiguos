/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.FieldWalk

/-!
# the result type of an applied method

after the fields and the recursion hypotheses are supplied, the body of the
method type reads as the motive applied to the constructed value.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {F : Family} {f j c : Nat} {M : Member} {C : Ctor}
  {p ms a hsp m : Tm}

/-- passing a whole field spine keeps the method and declaration substitutions in step. -/
theorem _root_.LambdaP.Full.Agrees.overFields (rest : List Arg) {before : List Arg} {σb l : Sub} {a c : Tm}
    (h : Agrees F before σb l)
    (args : SpineAt S (entries f F.params.length (ordinals before) rest) l a a c) :
    Agrees F (before ++ rest) (a.spineSub σb)
      (fieldSub (entries f F.params.length (ordinals before) rest) a l) := by
  induction rest generalizing before σb l a c with
  | nil => cases args; rw [List.append_nil]; exact h
  | cons arg rest ih =>
    cases args with
    | @cons e es b x a₀ a₁ z s s' _ _ tail =>
      rw [show before ++ arg :: rest = (before ++ [arg]) ++ rest by simp]
      cases arg with
      | ordinary k t =>
        have next := ih (h.ordinary k t x) (by simpa [ordinals_snoc, Arg.isOrdinary] using tail)
        rw [ordinals_snoc] at next
        simpa [entries, fieldSub, Arg.isOrdinary, Tm.spineSub] using next
      | recursive k ds j ix =>
        have next := ih (h.recursive k ds j ix x) (by simpa [ordinals_snoc, Arg.isOrdinary] using tail)
        rw [ordinals_snoc] at next
        simpa [entries, fieldSub, Arg.isOrdinary, Tm.spineSub] using next

end LambdaP.Full.Open
