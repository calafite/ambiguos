/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Fundamental
import LambdaP.Full.Tables

/-!
# instances of the interpretation theorem
-/

namespace LambdaP.Full.Tables

/-- the complete ordered signature of the successor example. -/
theorem model (R : Runtime) : Interprets program.sig program.sig R :=
  pure_program.ordered.literalModel (fun _ => rfl) R

/-- the transparent name computes in the model of the restricted machine. -/
theorem name_computes : Related program.sig (program.machine restricted) .litTy (.const 0) (.lit 4) :=
  Interprets.equality (model _) (.trans (.unfold (body := .prim 0 (.cons (.lit 3) .nil))
    rfl trivial ⟨trivial, trivial⟩ .litTy (.prim (p := next) rfl (.cons .lit .nil) .litTy)) (kernel 3))

/-- the kernel has a witness even when the machine omits an entry. -/
theorem omitted : restricted 0 (.pair (.lit 8) .nil) = none ∧
    Related program.sig (program.machine restricted) .litTy
      (.prim 0 (.cons (.lit 8) .nil)) (.lit 9) :=
  ⟨rfl, Interprets.equality (model _) (kernel 8)⟩

/-- a function that uses its argument in a primitive call. -/
abbrev increment : Tm := .lam true .litTy (.prim 0 (.cons (.var 0) .nil))

/-- the open body has a witness before an argument is supplied. -/
theorem open_call (R : Runtime) : Linked program.sig R [.litTy] .litTy
    (.prim 0 (.cons (.var 0) .nil)) (.prim 0 (.cons (.var 0) .nil)) :=
  model R (Γ := [.litTy]) (Judg.prim (p := next) (o := 0) rfl (.cons (.var .here) .nil)
    (i := 0) .litTy)

/-- beta and the primitive equation agree with the unique literal result. -/
theorem applied (n : Nat) :
    Reduces program.sig (.app true increment (.lit n)) (.lit (n + 1)) .litTy := by
  have eq : Equal program.sig (.app true increment (.lit n)) (.lit (n + 1)) .litTy :=
    .trans (.beta (B := .litTy) .litTy .litTy
      (.prim (p := next) rfl (.cons (.var .here) .nil) .litTy) .lit) (kernel n)
  obtain ⟨_, red, unique⟩ := Interprets.canonicity (model (program.machine restricted))
    (eq.endpoints pure_program.ordered .nil).1
  cases unique _ eq
  exact red

end LambdaP.Full.Tables
