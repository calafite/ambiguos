# The Ambiguos language

This page is a tour followed by a reference. Commands are described in
[cli.md](cli.md), and the rules of the two checkers in
[trusted-core.md](trusted-core.md).

- [Tour](#tour): [data and functions](#data-records-and-functions),
  [records](#record-literals-and-updates), [indexed families](#indexed-families-and-proofs),
  [holes](#holes), [type classes and IO](#type-classes-and-io),
  [partial definitions and `byRun`](#partial-definitions-and-byrun),
  [modules](#modules), [operators](#operator-fixities)
- [Semantics](#semantics): [`Prop`](#prop), [identity](#identity-types),
  [eta](#function-eta), [quotients](#quotient-types), [`propext`](#propositional-extensionality),
  [termination](#termination), [well-founded recursion](#well-founded-recursion),
  [data declarations](#data-declarations)
- [Syntax reference](#syntax-reference)

## Tour

A standalone file starts from an empty context and does not import the prelude.
Begin with `import prelude` if the file uses standard types (`Bool`, `Nat`,
`Maybe`, `List`, `Ordering`), type classes, guards, conditionals or `IO` helpers.
A file that declares `List`, `Bool`, `Maybe`, `Unit` or `Nat` itself must declare
them as the prelude does before a literal or a primitive operation can use them.

### Data, records and functions

Functions are defined by clauses, with boolean guards, pattern guards and `where`
blocks. Mutually recursive functions are checked for termination by the
size-change principle. General recursion needs `partial`.

```amb
import prelude

record Point :: Type where
    constructor MkPoint
    px :: Int
    py :: Int

manhattan :: Point -> Int
manhattan p = absVal (p.px) + absVal (p.py)
  where
    absVal n
      | n < 0 = 0 - n
      | otherwise = n

safeDouble :: Int -> Maybe Int -> Int
safeDouble fallback m = case m of
    Just x | Just doubled <- Just (x * 2) -> doubled
    _ -> fallback

isEvenNat :: Nat -> Bool
isOddNat :: Nat -> Bool

isEvenNat Zero = True
isEvenNat (Succ n) = isOddNat n

isOddNat Zero = False
isOddNat (Succ n) = isEvenNat n

partial collatzSteps :: Int -> Int
collatzSteps n
  | n <= 1 = 0
  | primIntMod n 2 == 0 = 1 + collatzSteps (n / 2)
  | otherwise = 1 + collatzSteps (3 * n + 1)
```

A `data` or `record` declaration may end with `deriving (Eq, Ord, Show, DecEq)`, or any
subset of those classes. The derived instances are checked like handwritten ones, and need
instances for the types of the fields.

### Record literals and updates

Braces after an atomic expression (a name, a parenthesised expression, or a
projection such as `r.origin`) are record syntax when they are empty or their
first field is followed by `=` or `,`. This example continues the one above:

```amb
record Rect :: Type where
    constructor MkRect
    origin :: Point
    width :: Int

at :: Int -> Int -> Point
at px py = Point { px, py }                -- punning: Point { px = px, py = py }

widen :: Int -> Rect -> Rect
widen n r = r { width = r.width + n }      -- functional update copies the other fields

nudge :: Rect -> Rect
nudge r = r { origin.px = r.origin.px + 1 } -- nested: r { origin = r.origin { px = ... } }
```

- A capitalised name heads a record **literal** (`Point { ... }`), which must give every field exactly once. Any other expression is **updated**: `e { f = v }` rebuilds `e`'s record with its constructor, copying the fields it does not mention, and has the same type as `e`. `e` is evaluated once (the parser binds it with `let`).
- Unknown fields, fields given twice, and missing literal fields are type errors. A field whose type depends on an updated field must be updated too: if a record has fields `n :: Nat` and `v :: Vec n Int`, then `s { n = 3 }` is rejected while `s { n = 3, v = xs }` is checked as usual.
- Braces holding anything else are an implicit argument: `k {Nat}`, `f {x}`, `f {r.x}`. A single punned field `{x}` therefore reads as an implicit argument; write `p { x = x }` instead.
- Projections and record braces bind more tightly than function application, as with Haskell's `OverloadedRecordDot` and record update: `f p.px` is `f (p.px)`, `a.b.c` is `(a.b).c`, and `f r.origin { px = 1 }` is `f (r.origin { px = 1 })`. A projection's `.` touches both sides (`f . g` is composition), and a capitalised `R.x` is one qualified name, not a projection.
- A projection `e.f` finds the field `f` through the type of `e`, not through the names in scope, so a local variable named like the field does not capture it (`\px p -> p.px` is `p`'s field), and two record types may declare fields of the same name: `e.f` picks the field of `e`'s record type. When the type of `e` is not known yet (an unannotated lambda parameter), the field must belong to exactly one record type. The plain field function `f` names the field of the most recently declared record.

There is no eta rule for records: `s` is not definitionally equal to
`MkS s.a s.b`.

### Indexed families and proofs

Matching on an indexed family refines its indices. Impossible constructors, such
as `VNil` at `Vec a (Succ n)`, and absurd equalities need no branch.

```amb
import prelude

data Vec (a :: Type) :: Nat -> Type where
    VNil :: Vec a Zero
    VCons :: {k :: Nat} -> a -> Vec a k -> Vec a (Succ k)

vhead :: Vec a (Succ n) -> a
vhead (VCons x _) = x

vappend :: Vec a n -> Vec a m -> Vec a (addition n m)
vappend VNil ys = ys
vappend (VCons x xs) ys = VCons x (vappend xs ys)

sym :: Id a x y -> Id a y x
sym Refl = Refl

trans :: Id a x y -> Id a y z -> Id a x z
trans Refl Refl = Refl

congProof :: (f :: a -> b) -> Id a x y -> Id b (f x) (f y)
congProof _ Refl = Refl

additionZeroRight :: (x :: Nat) -> Id Nat (addition x Zero) x
additionZeroRight Zero = Refl Nat Zero
additionZeroRight (Succ k) = cong Succ (additionZeroRight k)

absurdZeroEqSucc :: Id Nat Zero (Succ Zero) -> a
absurdZeroEqSucc prf = case prf of {}
```

### Holes

A named hole (`?goal`) records the expected type, the local context, index
refinements and active class constraints. In the REPL, `:hole` inspects a goal
and `:split` generates the constructor patterns that are possible.

```text
λ › data Vec (a :: Type) :: Nat -> Type where { VNil :: Vec a Zero; VCons :: {k :: Nat} -> a -> Vec a k -> Vec a (Succ k) }
✓ Processed Vec
λ › vhead :: Vec a (Succ n) -> a = \xs -> ?goal
⚠ Defined vhead :: {a :: Type} -> {n :: Nat} -> Vec a (Succ n) -> a
Unsolved goal(s):
  [?goal]
    Expected: a
    Context:
      ...
      a :: Type
      n :: Nat
      xs :: Vec a (Succ n)
λ › :hole goal
  [?goal]
    Expected: a
    Context:
      ...
      xs :: Vec a (Succ n)
λ › :split xs
case xs of
  VCons x xs -> ?
```

### Type classes and IO

Classes may have superclasses (`class Eq a => Ord a`) and higher-kinded
parameters (`Functor`, `Monad`). Definitions without a signature are generalised
over their type parameters and class constraints. `do`-notation works for any
`Monad`, including `IO`.

```amb
import prelude

-- Inferred type: {a :: Type} -> {{_dict :: Eq a}} -> (x :: a) -> (y :: a) -> (z :: a) -> Bool
bothEq x y z = (x == y) && (y == z)

sumMaybe :: Maybe Int -> Maybe Int -> Maybe Int
sumMaybe mx my = do
    x <- mx
    y <- my
    pure (x + y)

pairs :: [Int] -> [Int] -> [(Int, Int)]
pairs xs ys = do
    x <- xs
    y <- ys
    pure (x, y)

main :: IO Unit
main = do
    putStrLn "Hello from Ambiguos!"
    printInt 42
```

The type of a method may mention methods declared earlier in the class, so a
class can state laws about its operations. Each instance is checked against its
own earlier methods, and an instance with a false law is rejected. Instances are
checked for global coherence.

### Partial definitions and byRun

A `partial` definition is type checked but never unfolds during type checking.
Its return type needs a total witness that it has a member, so `partial` cannot
be used to inhabit `Void`.

`byRun e` evaluates a boolean expression while the program is checked and gives a
proof of `Id Bool e True`. The expression must

- be closed, with no holes and no unsolved arguments;
- not depend on the definition that is being checked;
- perform no `IO`;
- return `True` within one million steps.

```amb
import prelude

partial reachesOne :: Int -> Bool
reachesOne n
  | n <= 1 = True
  | primIntMod n 2 == 0 = reachesOne (n / 2)
  | otherwise = reachesOne (3 * n + 1)

collatz27 :: Id Bool (reachesOne 27) True
collatz27 = byRun (reachesOne 27)
```

`ambiguos check --trust` lists the partial constants and `byRun` facts of a file.
See [run facts](trusted-core.md#run-facts) for what the reported numbers mean.

### Modules

Files declare hierarchical module names. They import modules unqualified,
qualified with an alias, selectively, or with a `hiding` list.

```amb
module Geometry.Point

import prelude
import qualified Data.List as L
import Helpers (helperA, helperB, (<&>))
import Utils hiding (internalFn)
```

Names in an import list are separated by commas, with operators in parentheses
and an optional trailing comma. `()` imports no names and `hiding ()` hides
nothing. A list may span several lines if every continuation line is indented.
The older space-separated form `(helperA helperB)` is accepted but deprecated;
`ambiguos format` rewrites it, and one list cannot mix the two separators.

A top-level declaration cannot replace a name that is already declared or
imported, even one hidden from unqualified lookup. Local binders may shadow names.

A global is identified by its name alone. One load may therefore never contain two
different declarations of a name, whether the name is a type, constructor, record,
field, class, synonym or definition; whether it is exported or private; and
whichever kind of import reaches it. Such a load fails with `Conflicting
definitions for imported name 'E': declared by both '<path>' and '<path>'`, and one
of the declarations has to be renamed. A qualified alias (`A.name`) addresses a
declaration but does not make two declarations of one name distinct. Importing the
same file twice, or through a diamond, is fine.

The same rule holds in the REPL, where `:add` reports `the current session` as one
side of a conflict. For callers of the library: origins do not survive when a
returned `Context` is passed to a separate module load, so the loader treats the
names of that context as owned by the session.

### Operator fixities

`infixl`, `infixr` and `infix` declare associativity and a precedence from 0 to 9,
with several operators separated by commas (`infixr 5 +++, <:>`). A
space-separated list is still accepted, and `ambiguos format` prints commas.
Built-in operators have Haskell's fixities, including `infixr 5` for `:`.

```amb
import prelude

infixl 6 <+>

(<+>) :: Int -> Int -> Int
a <+> b = a + b
```

An operator with more arguments is defined as `(a <+> b) c = ...`.

Fixities travel with their operators through imports, transitively. A selective
import keeps the fixities of the operators it lists, and a `hiding` list drops
those of the operators it hides. A `qualified` import keeps them only under the
qualified name, so a bare operator of the same name keeps the importer's own or
default fixity. `check`, `run`, `format` and the REPL all use imported fixities.

## Semantics

### Prop

`Prop : Type` is the impredicative sort of propositions: a product into `Prop` is
in `Prop` whatever its domain. It is not cumulative with the `Type` universes, and
a proposition is rejected where a `Type` is expected (`Just p`, `[p]`).

Two proofs of one proposition are definitionally equal. Data in a `Type`,
propositions themselves, and proofs of different propositions are never identified
by this rule.

A match on a proof may produce something other than a proof only if the proposition
is empty, or is not mutual and has one constructor whose fields are proofs or result
indices. A
match whose only branch is a default does not look at the proof and is always
allowed.

Proofs are erased at run time. `byRun`, `run` and compiled programs never evaluate
them. A data field that is fixed by an index, such as `n` in
`MkHolds :: (n :: Nat) -> Holds n`, may be matched but not read; see
[erasure](trusted-core.md#runtime-erasure).

### Identity types

`Id A x y` is a proposition for `A` in any universe, so any two proofs of one
identity are equal. `J` and a match on `Refl` eliminate into any universe or into
`Prop`. They also reduce when the proof is not `Refl` but its two ends are
definitionally equal, as Lean's `Eq.rec` does. An identity between different
values stays stuck, so assuming `Id Type Nat Bool` never changes the type of a
value.

Because `Id` is a proposition, it cannot be the argument of a `Type` parameter, as
in `Maybe (Id Nat Zero Zero)`. Wrap it with `data Lift (p :: Prop) = Lift p`.

A match on `Refl` needs no branch when the ends clash as data: different
constructors, different literals, or a value that would be part of itself
(`Id Nat n (Succ n)`). Two constructors of a proposition never clash, because all
its proofs are equal. Type formers are not injective, so matching on an equation
between two types, such as `Id Type (List a) (List b)`, fails with `Dependent
elimination failed` unless the two sides are definitionally equal.

### Function eta

A function is definitionally equal to the lambda that applies it: `\x -> f x` and
`f`. With `Quot.sound` this proves function extensionality. There is no eta for
records or for `Unit`.

### Quotient types

`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and `Quot.sound` follow Lean. The one
computation rule is that `Quot.lift A r B f h (Quot.mk A r a)` reduces to `f a`.
Unlike in Lean, the carrier, the relation and the function are explicit arguments.

- The carrier is a type in any universe, and the quotient lives in the same
  universe. If the carrier is a proposition, so is the quotient.
- `Quot.lift` may target a type of any universe or a proposition. `Quot.ind`
  eliminates only into `Prop`.
- A class cannot be taken apart. A `case` on it accepts a variable or wildcard
  pattern only, and a match never solves or refutes `Quot.mk a = Quot.mk b`.
- `Quot.sound` is an axiom. Conversion keeps an elimination along it stuck, while
  `byRun`, `run` and compiled code erase the cast and compute.
- An unapplied `Quot` ranges over the lowest universe.

At run time a class is stored as its representative. The relation, the respect
proof and `Quot.sound` are erased. The five names are reserved, so a module qualifier
`Quot` cannot reach a member called `mk`, `lift`, `ind` or `sound`.

### Propositional extensionality

`propext :: {p q :: Prop} -> (p -> q) -> (q -> p) -> Id Prop p q` is an axiom, and a
reserved word. Nothing computes with it in the type checker, so a closed `Bool` that
casts along it may be stuck there. `byRun`, `run` and compiled code erase the cast.

### Termination

A definition that is not `partial` must be shown to terminate. One function must
decrease in some lexicographic order of its explicit parameters; a mutual group is
checked by the size-change principle. An argument is smaller when

- it is a field of a matched value, and the constructor declares that field with
  the datatype itself or with a partner of its mutual group;
- it is the result of applying a function field whose result is the datatype that
  owns the constructor, as in `depthOf (Branch children) = Succ (depthOf (children Zero))`;
- it is an `Int` that a comparison shows to be above a literal, made smaller by a
  positive literal.

A field whose declared type is a parameter, such as `x` in `x : xs`, is not smaller,
and a value whose type is a variable has no size. Rebuilding a value from its
fields is not a decrease.

### Well-founded recursion

The prelude declares Lean's accessibility predicate `Acc`, with `accInv`,
`accInduction` (induction into `Prop`), `WellFounded`, `accRec` and
`wellFoundedFix`. The recursors are built on the kernel constant `Acc.fix`, and
`accRecEq` and `wellFoundedFixEq` state their unfolding as propositions, through
`Acc.fixEq`.

Conversion never unfolds `Acc.fix`, so `Refl` does not unfold `accRec` or
`wellFoundedFix`; the error suggests `wellFoundedFixEq`, `byRun` or `measureFix`.
Two calls that differ only in their accessibility proofs are definitionally equal.
`run`, `byRun` and compiled code erase the accessibility proof and do compute. The
trust footprint lists `Acc.fix` and `Acc.fixEq` for definitions that use them;
`accInduction` and `accInv` use no axioms.

For recursion on a natural number measure, [`wellfounded.amb`](../wellfounded.amb)
provides `measureFix`, which uses no axioms and computes by `Refl` on concrete
inputs. Its unfolding equation `measureFixEq` uses `Quot.sound` and no other axiom.

Differences from Lean: `a` and `r` are explicit arguments of `Acc`; the motive of
`accRec` ranges over the lowest universe (`c :: a -> Type`); and `Acc.fix` and
`Acc.fixEq` are kernel constants.

### Data declarations

- A datatype must be strictly positive, and may not occur nested inside another
  datatype: `data Rose = Node (List Rose)` is refused.
- A constructor may not mention the datatype, or a mutual partner, in the
  arguments of the type it returns. A datatype may not occur in its own kind.
- The members of a mutual group must live in one sort.
- A parameter that changes in a recursive field (`Nest (Pair a a)` inside `Nest a`),
  or that a mutual partner lacks, counts as an index, and so does every parameter
  after it. Its type must fit in the universe of the datatype:
  `data Nest (a :: Type) :: Type` is refused and `data Nest (a :: Type) :: Type 1`
  is accepted, as is any parameter of a proposition.

## Syntax reference

A pattern variable that repeats a name within one clause or branch shadows the earlier
one.

### Universes and built-ins

| Construct | Meaning |
| :--- | :--- |
| `Type` | The lowest type universe, the same as `Type 0`; a definition or parameter written without a universe lives here, and there is no universe polymorphism |
| `Type 0`, `Type 1`, … | Stratified explicit predicative universe levels, numbered as in Lean: `Type 0` is `Type`, and `Type 1` is the universe that contains `Type`. Universes are not cumulative: `Nat :: Type` does not have the type `Type 1`, so `up :: Type 1; up = Nat` is refused, and a type must be written in the universe it lives in |
| `Prop` | Impredicative sort of propositions, `Prop : Type`; a product into `Prop` is in `Prop` whatever its domain, and `Prop` is not cumulative with `Type` |
| `Id A x y` | Propositional identity type (`x = y` at type `A`), a proposition for `A` in any universe; all its proofs are definitionally equal |
| `Refl A x` / `Refl` / `refl` | Reflexivity constructor (`Refl` / `refl` can also appear in patterns) |
| `J A x P d y p` | Primitive path-induction eliminator for `Id` |
| `Quot A r` | The quotient of the type `A` by a relation `r :: A -> A -> Prop`, in the sort of `A`; for a proposition `A` the quotient is a proposition |
| `Quot.mk A r a` | The class of `a` |
| `Quot.lift A r B f h q` | Lifts `f :: A -> B` to the quotient, given a proof `h` that `f` sends related elements to identical results; `Quot.lift A r B f h (Quot.mk A r a)` reduces to `f a`; `B` is a type of any universe or a proposition |
| `Quot.ind A r P m q` | Induction for a motive `P :: Quot A r -> Prop`; there is no elimination into `Type` other than `Quot.lift` |
| `Quot.sound A r a b h` | Axiom: `h :: r a b` gives `Id (Quot A r) (Quot.mk A r a) (Quot.mk A r b)` |
| `propext f g` | Axiom: `f :: p -> q` and `g :: q -> p` give `Id Prop p q`, with `p` and `q` implicit propositions; nothing computes with it |
| `Acc.fix a r c f x h` | Recursion on a proof `h :: Acc a r x`, for `a :: Type` and `c :: a -> Type`; stays stuck in conversion and steps by `f` in `run`, `byRun`, and compiled code without inspecting `h` |
| `Acc.fixEq a r c f x h k` | Propositional unfolding equation for `Acc.fix`, relating `Acc.fix a r c f x h` to `f x (\y ry -> Acc.fix a r c f y (k y ry))`; erased at run time |
| `Void` | Empty (uninhabited) type |
| `abort A v` | Ex falso quodlibet eliminator from `Void` to `A` |
| `Int`, `Float`, `Char`, `String` | Built-in arbitrary-precision integer, floating-point, character, and `[Char]` types |
| `IO a` | Primitive suspended I/O computation returning `a` |

### Functions and arguments

| Construct | Meaning |
| :--- | :--- |
| `A -> B` | Non-dependent function type |
| `(x :: A) -> B`, `(x y :: A) -> B` | Explicit dependent Pi type (with telescope grouping) |
| `{x :: A} -> B`, `{x y :: A} -> B` | Implicit dependent Pi type |
| `{{C}} -> B`, `C => B`, `(C1, C2) => B` | Instance / type class constraint Pi type |
| `\x -> t`, `\(x :: A) -> t`, `\{x :: A} -> t`, `\{x} -> t`, `\{{d}} -> t` | Inferred, explicitly typed, and implicit lambda abstractions; an implicit or instance binder may leave its type to be inferred |
| `\(x, y) -> t` | Pattern-destructuring lambda |
| `f x` | Explicit function application |
| `f {x}` | Explicit override for an implicit argument |
| `f {{dict}}` | Explicit override for a type class dictionary argument |

An implicit argument that nothing determines is an error, as in Lean (`don't know how to synthesize implicit argument`): `f Zero` with `f :: {v :: Void} -> Nat -> Void` is refused with `Cannot synthesize implicit argument 'v' of type: Void`, and so is `finToNat FZ` for a constructor whose index is free. The check runs once for every result of elaboration, so it covers definitions, local `where` and `let` definitions, instance methods, mutual and `partial` definitions, data and record declarations, run facts, REPL expressions and `main`. Inferred definitions still generalise (`emptyList = []`), and a written hole `?` is still reported as a goal.

### Literals, patterns and sugar

| Construct | Meaning |
| :--- | :--- |
| `42`, `3.14`, `'a'`, `"hello"` | `Int`, `Float`, `Char`, and `String` (`[Char]`) literals |
| `[x, y, z]` | List literal sugar (`x : y : z : []`) |
| `(x, y)`, `(x, y, z)` | Tuple value sugar (right-nested `Pair`) and type sugar (`Pair A B`) |
| `(+ 1)`, `(2 *)`, `(: [])`, `(R.<+> x)` | Operator sections: `(op e)` is `\y -> y op e` and `(e op)` is `\y -> e op y`. As in Haskell, `e` must bind at least as tightly as `op` (`(a * b +)` is fine, `(a + b *)` is rejected), and `(- e)` is negation, not a section. `(op)` alone is the prefix operator. |
| `data L a = Nil \| a :> L a`, `(:>) x xs` | Operator constructors: an operator starting with `:` names a constructor, declared infix or prefix (`Nil \| (:>) a (L a)`) in simple `data` declarations or as `(:>) :: a -> L a -> L a` in GADT-style ones, and matched infix (`x :> xs`, chains nest to the right regardless of fixity) or prefix (`(:>) x xs`) |
| `Point { px = 1, py = 2 }`, `p.px` | Record literal construction and postfix field projection (binds more tightly than application: `f p.px` is `f (p.px)`) |
| `<->`, `->>`, `::>`, `-->` | Operators are lexed by maximal munch, as in Haskell: a run of operator characters is a reserved symbol (`->`, `<-`, `::`, `=>`, `=`, `\|`, `:`) only if the whole run is one, and `--` starts a comment only when no other operator character follows the dashes |
| `Point { px, py }`, `p { px = 10 }`, `r { origin.px = 1 }` | Field punning, functional update, and nested update (see [records](#record-literals-and-updates)) |
| `?goal`, `?`, `_` | Named interactive proof hole / anonymous hole / anonymous placeholder (also the wildcard pattern). `?` is the hole sigil, not an operator character: `???` is three holes, so an operator cannot contain `?` |
| `let x = e1 in e2`, `let (x, y) = p in e` | Local definitions and tuple/pattern destructuring |
| `case e of { P1 -> b1; P2 \| c -> b2 }` | Pattern matching with optional boolean/pattern guards and `{}` for absurd elimination; a branch may end with a `where` block that scopes over its guards |
| `f x \| Just y <- g x, y > 0 = y` | Function clauses take boolean and pattern guards; one guard may list several, separated by commas (in `case` branches too) |
| `-f x`, `- a * b` | Prefix negation has the precedence of binary minus, as in Haskell: `-f x` is `-(f x)`, `- a * b` is `-(a * b)` and `- a + b` is `(-a) + b` |
| `case e as x return T of ...` | Dependent `case` with explicit return motive |
| `do { x <- ma; let y = f x; pure y }` | Polymorphic `Monad` `do`-notation (braced or layout-indented) |
| `term :: Type` | Inline type annotation |
