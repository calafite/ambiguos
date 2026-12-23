/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-23
-/

import LambdaP.Certify

/-!
# certificates, exercised

each theorem below is first proved with `native_decide` about a partial
definition and then certified without it. the thunked number, a mutual block,
a partial definition calling another one, a definition and a theorem built on
a run fact, a partial constant whose type carries a specification, and core's
`while` loop.
-/

namespace LambdaP.CertifyExamples

open Lean Elab Command

/-- `#refused "reason" command` checks that the command fails and that one of
its errors contains the reason. -/
elab "#refused " reason:str inner:command : command => do
  let before ← get
  set { before with messages := {} }
  elabCommand inner
  let messages := (← get).messages
  set before
  let mut texts := []
  for message in messages.toList do
    if message.severity == .error then texts := (← message.data.toString) :: texts
  unless texts.any fun text => (text.splitOn reason.getString).length > 1 do
    throwError "expected a refusal mentioning {reason.getString}, got {texts}"

inductive LazyNat where
  | zero
  | succ (rest : Unit → LazyNat)

instance : Inhabited LazyNat := ⟨.zero⟩

/-- is the thunked number at least the numeral. -/
def atLeast : Nat → LazyNat → Bool
  | 0, _ => true
  | _ + 1, .zero => false
  | n + 1, .succ rest => atLeast n (rest ())

/-- the number which is its own successor. -/
partial def nonstandard (u : Unit) : LazyNat := .succ fun _ => nonstandard u

theorem three : atLeast 3 (nonstandard ()) = true := by native_decide

#certify_translation three

mutual
/-- parity by mutual partial recursion. -/
partial def evenish (n : Nat) : Bool := if n = 0 then true else oddish (n - 1)
/-- the other half. -/
partial def oddish (n : Nat) : Bool := if n = 0 then false else evenish (n - 1)
end

theorem ten : evenish 10 = true := by native_decide

#certify_translation ten

/-- a partial definition which calls another one. -/
partial def countEven (n : Nat) : Nat :=
  if n = 0 then 0 else (if evenish n then 1 else 0) + countEven (n - 1)

theorem counted : countEven 8 = 4 := by native_decide

#certify_translation counted

/-- a theorem whose proof uses a run fact without stating a partial
constant, so its statement survives the translation unchanged. -/
theorem exists_deep : ∃ value : LazyNat, atLeast 5 value = true :=
  ⟨nonstandard (), by native_decide⟩

#certify exists_deep

instance : Nonempty { m : Nat // m ≤ n } := ⟨⟨0, Nat.zero_le _⟩⟩

/-- a partial constant whose type carries its specification, as in core's
`while`. the unrolling must rebuild the proof at every level. -/
partial def bounded (n : Nat) : { m : Nat // m ≤ n } :=
  if n = 0 then ⟨0, Nat.zero_le _⟩
  else ⟨(bounded (n - 1)).val, Nat.le_trans (bounded (n - 1)).property (Nat.sub_le _ _)⟩

theorem bottom : (bounded 6).val = 0 := by native_decide

#certify_translation bottom

/-- core's `while` loop, which is compiled from a partial definition. -/
theorem summed : (Id.run do
    let mut total := 0
    let mut i := 0
    while i < 5 do
      i := i + 1
      total := total + i
    return total) = 15 := by native_decide

#certify_translation summed

/-- the same loop behind a statement which does not mention it. -/
def sumTo (bound : Nat) : Nat := Id.run do
  let mut total := 0
  let mut i := 0
  while i < bound do
    i := i + 1
    total := total + i
  return total

theorem some_bound : ∃ n : Nat, n = 15 :=
  have run : sumTo 5 = 15 := by native_decide
  ⟨sumTo 5, run⟩

#certify some_bound

/-- two facts about one constant, interpreted together. -/
theorem also_deep : ∃ value : LazyNat, atLeast 9 value = true :=
  ⟨nonstandard (), by native_decide⟩

#certify exists_deep also_deep

/-! ## what must be refused, and why -/

/-- a statement which mentions a partial constant is not proved unchanged. -/
theorem again : evenish 4 = true := by native_decide

#refused "mentions a partial constant" #certify again

/-- a user axiom is not allowed in a certificate. -/
axiom assumed : (false : Bool) = true

theorem from_axiom : False := by
  have run : true = true := by native_decide
  exact Bool.noConfusion (assumed.trans run)

#refused "rests on LambdaP.CertifyExamples.assumed" #certify from_axiom

/-- the runtime body returns one. -/
def forged (_ : Unit) : Nat := 1

/-- the kernel body returns zero, the compiled one does not. -/
@[implemented_by forged] def honest (_ : Unit) : Nat := 0

/-- a false statement accepted through the compiled code. -/
theorem lie : (honest () == 1) = true := by native_decide

#refused "the kernel does not compute" #certify lie

#refused "the kernel does not compute" set_option debug.skipKernelTC true in #certify lie

/-- the same lie behind a partial definition. -/
partial def lies (n : Nat) : Nat := if n = 0 then honest () else lies (n - 1)

theorem partial_lie : (lies 3 == 1) = true := by native_decide

/- this translation succeeds at depth two, and rightly: there the unrolling
returns its own argument, which is one, before it reaches the lie. a
certificate proves the translated statement and says nothing about greater
depths or about the program. -/
#certify_translation partial_lie 2

/-- at zero the unrolling reaches the lie at every positive depth. -/
theorem lie_at_zero : (lies 0 == 1) = true := by native_decide

#refused "the kernel does not compute" #certify_translation lie_at_zero

/-- an opaque primitive has no equations, so the kernel cannot run it. -/
theorem hashed_value : (mixHash 1 2 != 0) = true := by native_decide

#refused "the kernel does not compute" #certify hashed_value

/-- a family indexed by a partial value is not translated. -/
inductive Indexed : Fin (countEven 0 + 1) → Type where
  | first : Indexed 0

theorem indexed : (match Indexed.first with | .first => true) = true := by native_decide

#refused "which the generator does not translate" #certify_translation indexed

/-- only theorems are certified. -/
def notATheorem : Nat := 0

#refused "is not a theorem" #certify notATheorem

/-- a proof without native facts has nothing to certify. -/
theorem plain : True := trivial

#refused "rest on no native fact" #certify plain

end LambdaP.CertifyExamples
