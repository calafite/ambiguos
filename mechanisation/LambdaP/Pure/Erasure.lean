/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Basic
import LambdaP.Pure.Syntax

/-!
# erasure

types, reflexivity and motives become the placeholder, dropped arguments and
their binders disappear, and the recursors of natural numbers and trees become
global functions of the erased language.
-/

namespace LambdaP.Pure

/-- the runtime index of a variable: the number of kept binders inside it. -/
def position : List Bool → Nat → Nat
  | [], n => n
  | _ :: _, 0 => 0
  | true :: marks, n + 1 => position marks n + 1
  | false :: marks, n + 1 => position marks n

/-- the case analysis inside the recursor of natural numbers. its environment
holds the number, the successor method and the zero method. -/
def natCase : Expr :=
  .case (.var 0)
    (.alt 0 (.var 2)
      (.alt 1
        (.app (.app (.var 2) (.var 0))
          (.app (.app (.app (.glob (.total 0)) (.var 3)) (.var 2)) (.var 0)))
        .noalt))

/-- the case analysis inside the recursor of trees. its environment holds the
tree and the step. -/
def treeCase : Expr :=
  .case (.var 0)
    (.alt 0
      (.app (.app (.app (.var 3) (.var 0)) (.var 1))
        (.lam (.app (.app (.glob (.total 1)) (.var 4)) (.app (.var 2) (.var 0)))))
      .noalt)

/-- the runtime environment of the pure target. -/
def machine : Runtime where
  globals
    | .total 0 => some (.lam (.lam (.lam natCase)))
    | .total 1 => some (.lam (.lam treeCase))
    | _ => none
  delta _ _ := none
  higher _ := .trap

/-- erases a term under the relevance marks of its context. -/
def erase (marks : List Bool) : Tm → Expr
  | .var n => .var (position marks n)
  | .sort _ => .unit
  | .pi _ _ _ => .unit
  | .lam true b => .lam (erase (true :: marks) b)
  | .lam false b => erase (false :: marks) b
  | .app true f a => .app (erase marks f) (erase marks a)
  | .app false f _ => erase marks f
  | .letE true a b => .letE (erase marks a) (erase (true :: marks) b)
  | .letE false _ b => erase (false :: marks) b
  | .bool => .unit
  | .tt => .con 1 .nil
  | .ff => .con 0 .nil
  | .boolElim _ t f b =>
      .case (erase marks b) (.alt 1 (erase marks t) (.alt 0 (erase marks f) .noalt))
  | .nat => .unit
  | .zero => .con 0 .nil
  | .succ n => .con 1 (.pair (erase marks n) .nil)
  | .natElim _ z s n =>
      .app (.app (.app (.glob (.total 0)) (erase marks z)) (erase marks s)) (erase marks n)
  | .void => .unit
  | .abort _ => .trap
  | .id _ _ _ => .unit
  | .refl _ => .unit
  | .jElim _ d _ => .jay (erase marks d)
  | .wty _ _ => .unit
  | .sup a f => .con 0 (.pair (erase marks a) (.pair (erase marks f) .nil))
  | .wElim _ s w => .app (.app (.glob (.total 1)) (erase marks s)) (erase marks w)

/-- no dropped variable survives erasure. -/
def Erasable (marks : List Bool) : Tm → Prop
  | .var n => marks[n]? = some true
  | .lam k b => Erasable (k :: marks) b
  | .app true f a => Erasable marks f ∧ Erasable marks a
  | .app false f _ => Erasable marks f
  | .letE true a b => Erasable marks a ∧ Erasable (true :: marks) b
  | .letE false _ b => Erasable (false :: marks) b
  | .boolElim _ t f b => Erasable marks t ∧ Erasable marks f ∧ Erasable marks b
  | .succ n => Erasable marks n
  | .natElim _ z s n => Erasable marks z ∧ Erasable marks s ∧ Erasable marks n
  | .jElim _ d _ => Erasable marks d
  | .sup a f => Erasable marks a ∧ Erasable marks f
  | .wElim _ s w => Erasable marks s ∧ Erasable marks w
  | _ => True

end LambdaP.Pure
