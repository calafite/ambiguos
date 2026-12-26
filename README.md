# Ambiguos

[![CI](https://github.com/calafite/ambiguos/actions/workflows/ci.yml/badge.svg)](https://github.com/calafite/ambiguos/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Language: Haskell](https://img.shields.io/badge/Haskell-GHC%209.10-5e5086.svg)](https://www.haskell.org/)

**Ambiguos** is a dependently typed functional programming language and interactive proof assistant founded on a predicative calculus of inductive constructions with an impredicative proposition sort in its trusted core, Martin-Löf identity types, non-cumulative type universes, higher-kinded type classes, and a glued Normalization-by-Evaluation (NbE) kernel.

![Ambiguos interactive REPL showcase](docs/repl-showcase.jpg)

---

## Key Features

- **Impredicative Prop in the Trusted Core**: `Prop` is available in source declarations and types, with `Prop : Type`, impredicative products, and no cumulativity with Type universes. Eliminating a proposition into `Type` is allowed only for empty propositions and single-constructor ones whose fields are proofs or result indices. The elaborator reports violations with a readable diagnostic, and every module, REPL declaration, and REPL expression that mentions `Prop` (directly or through an import) is also verified by the independent Core, so a rejected elimination cannot slip through a `where` clause, a local function, or the REPL. A construct the Core adapter cannot lower is an error, never a skip.
- **Identity Type in `Prop`**: `Id A x y` is a proposition for `A` at any universe, so two proofs of one identity are definitionally equal (uniqueness of identity proofs holds by conversion, in the elaborator and in the Core). `J` and a match on `Refl` eliminate into any universe, a proposition or a type of higher universe, and reduce K-like: a proof that is not `Refl` but whose two ends are definitionally equal reduces `J` and a `Refl` match like `Refl` does, as Lean's `Eq.rec` does. An identity between different values stays stuck, so an assumed `Id Type Nat Bool` never lets a value change type. Because `Id` is a proposition it cannot be an argument of a `Type` parameter (`Maybe (Id Nat Zero Zero)`); wrap it in a `data Lift (p :: Prop) = Lift p`.
- **Accessibility and Well-Founded Recursion**: the prelude declares Lean's `Acc` (a datatype in `Prop` with the constructor `AccIntro`), its recursor `accRec` into any type, `accInv`, `WellFounded` and `wellFoundedFix`, as ordinary definitions that the independent Core checks itself (`accRec` is structural recursion through a function field). The kernel also provides the accessibility recursor `Acc.fix` and its propositional unfolding equation `Acc.fixEq` (over the standard `Acc` datatype checked by both checkers and tracked in `check --trust`), while `prelude.amb` still defines `accRec` as before. Conversion keeps `Acc.fix` stuck; `run`, `byRun`, and compiled native code erase the accessibility proof and evaluate `Acc.fix` by its functional, and no K-like rule applies to `Acc`. See Trusted Core Status.
- **Quotient Types**: `Quot A r`, `Quot.mk A r a`, `Quot.lift A r B f h q`, `Quot.ind A r P m q` and `Quot.sound A r a b h` with Lean's typing and its one computation rule, `Quot.lift A r B f h (Quot.mk A r a)` reduces to `f a`, in the elaborator, in the independent Core, in `byRun` and in the native compiler. A class is stored as its representative at run time and a lift applies its function to it, as Lean's compiler does; the respect proof `h`, the relation and `Quot.sound` are erased. `Quot.sound` is the first axiom of the language, so a program that uses it is listed in the `--trust` footprint, and an elimination of `Id` along it stays stuck. Unlike Lean, the carrier, the relation and the function are explicit arguments. As in Lean, a carrier may be a proposition, and then the quotient is a proposition too.
- **Definitional Proof Irrelevance**: two proofs of the same proposition are definitionally equal, both in the elaborator's unifier and, independently, in the Core. The Core derives everything itself: it infers the type of the first term, requires the inferred sort of that type to be `Prop`, and requires the other term's type to be convertible with it. Data in a `Type`, a proposition itself, proofs of different propositions, and terms whose type cannot be read are never identified. Proofs are also erased at run time, by sort: the strict evaluator behind `byRun` and the native compiler never evaluate a value whose type is a proposition.
- **Indexed Inductive Families & `Refl` Matching**: GADT-style indexed families (`Vec`, `Fin`), first-order dependent index unification, automatic elimination of absurd branches (`Fin Zero`, `Id Nat Zero (Succ Zero)`), and direct pattern matching on `Refl` alongside the primitive `J` eliminator.
- **Type Classes, Superclasses & Higher-Kinded Types**: Dictionary-passing elaboration supporting superclass hierarchies (`class Eq a => Ord a`, `class Semigroup a => Monoid a`), higher-kinded parameters (`Functor`, `Monad`), automatic constraint generalisation on unannotated definitions, and global instance coherence verification.
- **Interactive Proof Assistant**: Named typed holes (`?goal`) reporting expected types, local contexts, dependent index refinements, and active class constraints; `:hole` inspection; type-directed `:split` case-splitting that omits impossible constructors; binder-named metavariables; compact side-by-side type mismatch diagnostics; and context-aware tab completion.
- **Glued NbE Kernel**: De Bruijn level (`NLevel`) single-pass capture-avoiding quotation, lazy glued definitions (`VGlued`) that preserve folded calls such as `addition x y` in types and diagnostics while short-circuiting syntactic conversion checks, and true weak-head normalisation (`evaluateWeakHeadNormalForm`).
- **Function Eta**: a function is definitionally equal to the lambda that applies it, `(\x -> f x)` and `f`, in the elaborator's conversion, in its unifier (which can solve a metavariable under the lambda) and independently in `Core.Check`, for variables, stuck terms, definitions and constructors that still wait for arguments. With `Quot.sound` this proves function extensionality, as in Lean: the class of `f` and the class of `g` are identified, and applying the function that reads a class to either gives `\x -> f x` and `\x -> g x`, which are `f` and `g` by eta. Eta for records and structures (`s = MkS s.a s.b`) is not implemented, because it needs the type of a stuck term during conversion.
- **Native Compiler & Ownership-Checked Runtime**: Whole-program compilation through erased LIR, ANF/closure-converted LCNF, bounded optimization, explicit reference counting, deterministic LLVM IR, and a packaged C99 runtime. The backend supports algebraic data and cases, higher-order functions and partial applications, tail recursion, arbitrary-precision integers, floats, UTF-8 strings, and suspended `IO`, then links a standalone executable with `clang`.
- **Ergonomic Surface Language & CLI**: Algebraic records with `.field` projections, Haskell-style offside layout, boolean and pattern guards (`| cond = ...`, `| Just x <- expr -> ...`), `where` clauses, qualified/selective module imports, pure `IO` effects with polymorphic `do`-notation, and CLI `check`, `compile`, `format`, and `run` subcommands.

---

## Quickstart & CLI Usage

### Prerequisites

- **GHC** `>= 9.10`
- **cabal-install** `>= 3.4`
- **clang** (required only for `ambiguos compile`'s default native executable target)

### Building, Installing & Running

```sh
# Build library, CLI/REPL executable, and test suite
cabal build all

# Optional: install the `ambiguos` binary onto your PATH
cabal install exe:ambiguos --overwrite-policy=always

# Start the interactive REPL preloaded with the standard prelude
cabal run ambiguos -- prelude.amb

# Start an empty REPL session
cabal run ambiguos

# Typecheck one or more source files without entering the REPL
cabal run ambiguos -- check prelude.amb bindings.amb filter.amb chuddy.amb

# Pretty-print a formatted file to stdout
cabal run ambiguos -- format filter.amb

# Typecheck and execute `main :: IO a`
cabal run ambiguos -- run program.amb

# Compile main :: IO a to a standalone native executable (clang required)
cabal run ambiguos -- compile program.amb -o program
./program

# Inspect deterministic compiler stages instead of linking
cabal run ambiguos -- compile program.amb --emit-lir
cabal run ambiguos -- compile program.amb --emit-lcnf
cabal run ambiguos -- compile program.amb --emit-closed-lcnf
cabal run ambiguos -- compile program.amb --emit-ll
```

> **Note on `emptyContext` and `import prelude`**: Standalone `.amb` files start from `emptyContext` and do not implicitly import `prelude.amb`. A file that declares `List`, `Bool`, `Maybe`, `Unit` or `Nat` itself must declare them as the prelude does before a literal or a primitive operation can use them. Any file using standard types (`Bool`, `Nat`, `Maybe`, `List`, `Ordering`), type classes (`Eq`, `Ord`, `Functor`, `Monad`), guards/conditionals, or `IO` helpers should begin with `import prelude`.

### CLI Subcommands

| Command | Description |
| :--- | :--- |
| `ambiguos [file.amb]` | Start the interactive REPL (optionally verifying and loading `file.amb`). |
| `ambiguos check [--core] [--trust] <file.amb>...` | Typecheck one or more `.amb` files (including transitive imports and goal checks) without starting the REPL. `--core` also verifies the whole context with the independent Core checker, and `--trust` prints the trust footprint. `--core-steps <n>` raises the number of steps that the Core may spend on one comparison, here and in `run`, `compile` and the REPL. |
| `ambiguos compile <file.amb> [-o out] [--emit-exe\|--emit-ll\|--emit-lir\|--emit-lcnf\|--emit-closed-lcnf]` | Compile a goal-free module. The default (`--emit-exe`) validates `main :: IO a`, emits LLVM, and links a standalone executable with `clang -O2` and the packaged C99 runtime. The other flags write deterministic textual compiler stages. |
| `ambiguos format <file.amb>` | Parse and print formatted source to `stdout` (respecting declared operator fixities; comments are not preserved in the AST). Formatting never changes a program: the output parses back to the same syntax tree, keeping explicit implicit `{e}` and instance `{{e}}` arguments. |
| `ambiguos run <file.amb>` | Typecheck `file.amb` and execute `main :: IO a` through the NbE/interpreter path (not the native compiler; see `compile`). |
| `ambiguos --help` | Print CLI usage summary. |

### REPL Commands

| Command | Alias | Description |
| :--- | :--- | :--- |
| `<name> = <term>` | — | Typecheck, infer/generalise type, and bind a global definition. |
| `<name> :: <type> = <term>` | — | Typecheck against an explicit signature and bind a global definition. |
| `<expr>` | — | Infer the normalised type of `<expr>` and evaluate it to normal form. |
| `:load <file>` | `:l` | Reset context, then load and verify `<file>`. |
| `:add <file>` | `:a` | Load and verify `<file>`, layering definitions onto the current context. |
| `:reload` | `:r` | Reload the most recently loaded file from an empty context. |
| `:type <expr>` | `:t` | Synthesize and display the normalised type of `<expr>`. |
| `:info <ident>` | `:i` | Show signature, definition, or constructor summary for `<ident>`. |
| `:browse` | `:env` | List all data types and symbols currently in scope with their types. |
| `:goals` | — | Re-print unsolved goals from the most recent statement. |
| `:hole [name]` | — | Inspect a specific hole (`?name` or numeric id) or all unsolved goals. |
| `:split <var> [?hole]` | — | Type-directed case split on `<var>` in a goal, omitting impossible branches. |
| `:set +implicits \| -implicits` | — | Show or hide implicit `{...}` and instance `{{...}}` arguments in output. |
| `:paste` | — | Enter multi-line paste mode (finish with an empty line or `Ctrl-D`). |
| `:!<command>` | — | Execute a system shell command. |
| `:help` | `:?` | Show summary of REPL commands and statement forms. |
| `quit` | — | Exit the interactive session. |

---

## Language Tour

### 1. Inductive Data, Records, Guards & Mutual Recursion

Ambiguos supports standard algebraic data types, record types with named constructors and `.field` projections, boolean and pattern guards, `where` clauses, mutually recursive functions checked by size-change termination, and explicit `partial` definitions for general recursion:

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

#### Record literals, punning and updates

Braces after an atomic expression (a name, a parenthesised expression, or a projection such as `r.origin`) are record syntax when they are empty or their first field is followed by `=` or `,`:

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

### 2. Indexed Families & Equational Proofs

GADT-style indexed families refine type indices during pattern matching. Impossible constructors (like `VNil` for `Vec a (Succ n)`) and absurd equality proofs (`Id Nat Zero (Succ Zero)`) are automatically ruled out:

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

### 3. Hole-Driven Proof Development

Named holes (`?goal`) record the expected type, local context, dependent index refinements, and active type class constraints. In the REPL, `:hole` inspects a goal and `:split` generates valid constructor patterns while pruning unreachable branches:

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
  VCons x xs1 -> ?
```

### 4. Type Classes, Higher-Kinded `Functor`/`Monad` & `IO`

Unannotated definitions automatically generalise polymorphic type parameters and class constraints. `do`-notation desugars polymorphically via `Monad` (`>>=`, `pure`) and runs `IO` actions via `ambiguos run`:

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

### 5. Modules & Operator Fixities

Files declare hierarchical module names and import modules unqualified, qualified with an alias, selectively, or with `hiding` lists. Custom operators declare associativity and precedence (`0`–`9`) with `infixl`, `infixr`, and `infix`, listing the operators separated by commas as in Haskell (`infixr 5 +++, <:>`; a space-separated list is still accepted, and `ambiguos format` prints commas). Built-in operators have Haskell's fixities, including `infixr 5` for `:` (`1 : 2 : []` is `1 : (2 : [])`, and `x : xs ++ ys` is `x : (xs ++ ys)`). An operator may be defined infix (`a <+> b = ...`, or `(a <+> b) c = ...` with more arguments):

```amb
module Geometry.Point

import prelude
import qualified Data.List as L
import Helpers (helperA, helperB, (<&>))
import Utils hiding (internalFn)

infixl 6 <+>

addInt :: Int -> Int -> Int
addInt x y = x + y

(<+>) :: Int -> Int -> Int
a <+> b = addInt a b
```

Import lists use Haskell's syntax: names separated by commas, operators in parentheses, an optional trailing comma, and `()` to import no names (`hiding ()` hides nothing). A list may span several lines as long as every continuation line is indented. The older space-separated form `(helperA helperB)` is still accepted but deprecated, and `ambiguos format` rewrites it with commas; a single list cannot mix the two separators.

Fixity declarations travel with their operators across imports, transitively: `import prelude` is enough to parse the prelude's `infixr 1 ==< ==<> >==` chains. A selective import keeps the fixities of the operators it lists, a `hiding` list drops the fixities of the operators it hides, and a `qualified` import keeps them only under the qualified name, so a bare operator of the same name keeps the importer's own (or default) fixity. `ambiguos check`, `run`, `format` and the REPL all parse with these imported fixities.

Top-level declarations cannot replace a name already declared or imported, including a name hidden from unqualified source lookup. Use a distinct top-level name instead. Lexical binders such as lambda and `let` parameters may still shadow names locally. Import merging tracks each binding's origin using a canonical module path and declaration allocation slot: repeated and diamond imports of one file share identity. A global is identified by its name alone (types, constructors, records, fields, classes, type synonyms, definitions and the prelude's own names), so one load may never contain two different declarations of one name, whether the imports are qualified, aliased, selective, hiding or reached through other modules, and whether the name is exported or private to its module. Such a load is rejected with `Conflicting definitions for imported name 'E': declared by both '<path>' and '<path>'`, as Lean rejects a declaration that its environment already contains; rename one of the declarations. This also covers the REPL (`:add` on top of a session that already owns the name reports `the current session` as one side). Qualified aliases (`A.name`) address one declaration through its module prefix; they do not make two same-named declarations distinct. Origin metadata does not survive when a caller passes the returned `Context` into a separate module load, so the loader treats the names of that context as owned by the session.

---

## Syntax Reference

### Universes & Built-ins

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

### Function Types, Lambdas & Application Visibilities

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

### Literals, Patterns & Sugar

| Construct | Meaning |
| :--- | :--- |
| `42`, `3.14`, `'a'`, `"hello"` | `Int`, `Float`, `Char`, and `String` (`[Char]`) literals |
| `[x, y, z]` | List literal sugar (`x : y : z : []`) |
| `(x, y)`, `(x, y, z)` | Tuple value sugar (right-nested `Pair`) and type sugar (`Pair A B`) |
| `(+ 1)`, `(2 *)`, `(: [])`, `(R.<+> x)` | Operator sections: `(op e)` is `\y -> y op e` and `(e op)` is `\y -> e op y`. As in Haskell, `e` must bind at least as tightly as `op` (`(a * b +)` is fine, `(a + b *)` is rejected), and `(- e)` is negation, not a section. `(op)` alone is the prefix operator. |
| `data L a = Nil \| a :> L a`, `(:>) x xs` | Operator constructors: an operator starting with `:` names a constructor, declared infix or prefix (`Nil \| (:>) a (L a)`) in simple `data` declarations or as `(:>) :: a -> L a -> L a` in GADT-style ones, and matched infix (`x :> xs`, chains nest to the right regardless of fixity) or prefix (`(:>) x xs`) |
| `Point { px = 1, py = 2 }`, `p.px` | Record literal construction and postfix field projection (binds more tightly than application: `f p.px` is `f (p.px)`) |
| `<->`, `->>`, `::>`, `-->` | Operators are lexed by maximal munch, as in Haskell: a run of operator characters is a reserved symbol (`->`, `<-`, `::`, `=>`, `=`, `\|`, `:`) only if the whole run is one, and `--` starts a comment only when no other operator character follows the dashes |
| `Point { px, py }`, `p { px = 10 }`, `r { origin.px = 1 }` | Field punning, functional update, and nested update (see [records](#record-literals-punning-and-updates)) |
| `?goal`, `?`, `_` | Named interactive proof hole / anonymous hole / anonymous placeholder (also the wildcard pattern). `?` is the hole sigil, not an operator character: `???` is three holes, so an operator cannot contain `?` |
| `let x = e1 in e2`, `let (x, y) = p in e` | Local definitions and tuple/pattern destructuring |
| `case e of { P1 -> b1; P2 \| c -> b2 }` | Pattern matching with optional boolean/pattern guards and `{}` for absurd elimination; a branch may end with a `where` block that scopes over its guards |
| `f x \| Just y <- g x, y > 0 = y` | Function clauses take boolean and pattern guards; one guard may list several, separated by commas (in `case` branches too) |
| `-f x`, `- a * b` | Prefix negation has the precedence of binary minus, as in Haskell: `-f x` is `-(f x)`, `- a * b` is `-(a * b)` and `- a + b` is `(-a) + b` |
| `case e as x return T of ...` | Dependent `case` with explicit return motive |
| `do { x <- ma; let y = f x; pure y }` | Polymorphic `Monad` `do`-notation (braced or layout-indented) |
| `term :: Type` | Inline type annotation |

---

## Compiler & Kernel Architecture

```mermaid
flowchart LR
    Src["Source (.amb / REPL)"] --> Lex["Lexer + Offside Layout"]
    Lex --> Par["Parser + Pattern Compiler"]
    Par --> TC["Bidirectional Elaboration"]
    TC <--> NbE["Glued NbE Kernel"]
    TC --> Eval["Normaliser / IO Runner"]
    TC -. "partial lowering; trust gate not default" .-> Core["Independent Core Checker"]
    TC --> Erase["Erasure + LIR lint"]
    Erase --> LCNF["ANF LCNF + Closure Conversion"]
    LCNF --> Opt["Bounded Optimization + Reachability"]
    Opt --> RC["Ownership + RC Verification"]
    RC --> LLVM["LLVM IR"]
    LLVM --> Native["clang + C99 Runtime"]
    Par --> Pretty["Fixity-Aware Formatter"]
```

### Native Compilation Pipeline

`ambiguos compile` loads imports, rejects unsolved goals, erases proof-only terms, and lints executable LIR. It lowers to ANF LCNF, lifts closures, prepares direct/tail/PAP calls, then runs bounded simplification, dictionary specialization, inlining, case-of-case, and dead-argument elimination. Native and LLVM targets retain declarations reachable from `main`, insert and independently lint reference-count operations, emit deterministic LLVM 21-compatible IR, and link against `rts/amb_rts.c`.

The runtime uses tagged 64-bit values, canonical arbitrary-precision integers beyond the fixnum range, boxed floats and strings, constructors, PAPs, suspended IO, and checked `reset`/`reuse`. Borrowed-parameter inference, last-use ownership moves, ASan/UBSan fixtures, forced-sharing probes, and zero-live-object checks protect the native path. Intermediate emit flags are intended both for debugging and for keeping each compiler boundary independently inspectable.

### Trusted Core Status

`Core.Syntax`, `Core.Check`, and `Core.Validate` form an independent de Bruijn-based checker for universes, dependent functions, identity types, data declarations, positivity, qualified globals, and dependent constructor/literal/`Refl` cases. Surface lowering now covers real explicit-motive constructor, indexed-family, literal/default, and equality cases, but full definition lowering and independent termination certificates are still in progress. It runs on every module, and what it cannot read is refused, as described below. A refusal of the Core is worded as a sentence in surface syntax (`type mismatch: expected NatLt _b2 _b1, but found NatLt _b2 (Succ _b2)`, `the definition 'f' is not shown to terminate: ...`, `the core cannot read this branch of a match: ...`), never as the printed form of the checker's data; a variable that the failing term leaves free reads as `_b` followed by its distance.

`Core.Gate` runs on every module and every REPL declaration and expression: module loading, the REPL, `check`, `run`, and `compile` lower the context into Core and verify it, collecting every error instead of the first. Every failure is an error, whatever the module mentions: a disagreement, a construct that the lowering cannot read (a local definition that is `partial`, a match whose guards may all fail, a match without branches on an equation that only an induction refutes, an operation on floats or arrays that a statement needs computed), and a check that used up its step budget. A definition that only the elaborator has seen is never accepted, so `check`, `check --core`, the REPL, `run` and `compile` refuse the same programs; `--core` only adds the words `core verified` to the answer. The message names the construct. One comparison may take 10000 steps; `--core-steps <n>`, before or after the file of any command that checks a program, raises that number (`ambiguos check --core-steps 1000000 paper/benchmarks/bench_prime_kernel.amb`). A larger budget lets the Core look longer and never accepts what it has not finished. A definition the Core cannot read keeps its type and loses its body, and a datatype loses only the constructor the Core cannot read, so the rest of the module is still checked and `Core.Gate.coreFailures` lists every failure. Every phase of the validation looks at every item whatever the phases before it found, so a failure in one definition never hides a datatype that is not strictly positive; inside one definition only the first error is reported. The Core enforces the large elimination rule itself: a case whose scrutinee is a proposition may produce a non-proof only if the proposition is empty, or is not mutual (nested occurrences are already rejected by the positivity checker) and has one constructor whose non-parameter fields are proofs or occur directly among the result indices. The elaborator repeats the datatype part of that rule after a case's branches are solved, so `where` clauses, local functions without signatures, and lambdas get the same readable diagnostic (`cannot eliminate proposition 'P' into Type`). The elaborator also rejects `Prop` where `Type` is expected, including a proposition passed for an implicit or explicit `Type` argument (`Just p`, `[p]`) and an unapplied type family used as a type (`g :: List -> Nat`); the Core gate repeats these checks as a second line of defence. The Core also verifies the real body of every `partial` definition (it is type checked but never unfolded), and the REPL gate verifies every expression, not only those with a `case`. The prelude is known by its text, which the checker carries from the day it was built (`StandardPrelude`), and never by the name of a file: a library in another `prelude.amb`, or a prelude that was edited since the build, is a library like any other, and the axioms it uses are listed by `check --trust`. In the REPL, an expression that contains a `case` without an explicit motive in an unannotated lambda cannot be lowered and is rejected.

Proof irrelevance is a conversion rule, not a reduction rule. `Core.Check.convertibleIn` takes the types of the free variables, innermost first. Two terms are compared in this order: identical terms are accepted at once, then two proofs are decided by their propositions alone, equal when these are convertible and different otherwise, and only then are the terms reduced, definitions unfolded and the structures compared. So a proof is never reduced to compare it, and two large proofs built from shared definitions are never unfolded. The proof test infers the type of the left term, checks that this type has sort `Prop`, and then converts the two types, so a failed inference, an unknown scope or a closed-term call that mentions a free variable all compare normally. Functions into a proposition are proofs as well. The bodies of constructor alternatives sit in a scope where every field has the type its declaration gives it at the parameters of the scrutinee, so a field that is a proof counts as one. A `case` stuck on a proof never computes, and two stuck `case` expressions agree only when their alternatives agree (the elaborator never reads a pattern variable as a proof). The elaborator reads the type of a variable, an application of variables, a term headed by `J` or `abort` or a function with a written parameter type straight from its context, never guesses, and treats an unsolved metavariable as no; it compares two stuck cases only when their patterns have one shape. Because two proofs of one proposition are equal, the elaborator no longer takes a clash between two constructors of a proposition (or a proof occurring inside itself) as a sign that an index match is impossible, so an empty match over `Wrap RightChoice` for `data Wrap :: Choice -> Type where MkWrap :: Wrap LeftChoice` is a non-exhaustive match. Conversion sites that have no type to offer (`Core.Validate` constructor checks and the elaborator's value equality used by case splitting and the Core lowering adapter) still compare without irrelevance. Known gaps against Lean: the elaborator does not know that a field bound by a case pattern is a proof, so it does not identify two type level cases that differ only in that field (the Core does), and a conversion that exceeds the Core step budget is reported rather than decided.

A `case` whose only branch is a default branch does not look at its scrutinee, so it is allowed on a proposition whatever its result is; any constructor branch keeps the elimination rule. The path eliminator `J` accepts a motive that returns a proposition as well as one that returns a type.

K-like reduction and the identity type. `J` contracts to its base case when its proof is `Refl`, or when the two ends of the proof's type are definitionally equal, and a match with a `Refl` branch does the same; the proof itself is never reduced to find out (`Core.Check.contractPath`, `contractCase`), the Core infers its type in a nested run, and the elaborator reads the ends from the eliminator. With an impredicative `Prop` this rule can run for ever on a proof: `propext`, or a hypothesis that identifies inhabited propositions, gives a closed proof that contracts to itself (the term of Abel and Coquand, `ProofConversionTests`). Two rules keep such a term harmless. Irrelevance is asked before anything is reduced, and the elaborator's value comparison contracts a stuck `J` only when it can read that the result is data or a type, from the declared types of the names and the domains of the binders it has entered (`Evaluation.TypeSort`); a result that is a proof, or that it cannot judge, stays stuck. The interactive session shows a proof as it stands and does not run it. The Core spends at most half of the remaining conversion budget in every nested run, so a term that needs more ends in the readable budget error. What is left of the hazard is a proof given to a match on a proposition with one constructor, such as `Acc`: the Core reduces that proof, as Lean does, and a looping one ends in the budget error (`CoreIdentityTests` pins that a nested reduction stops there). A hypothesis between different values never reduces: `Id Type Nat Bool` gives a stuck cast whose type does not convert to `Bool`, and under a false hypothesis such as that one nothing is run. Index unification keeps distinct constructors of data apart (`Id Bool True False` has an empty match) but never uses two constructors of a proposition to rule a match out, solves two proofs of one proposition without a clash (`Id (Wrap Choice) (MkWrap LeftChoice) (MkWrap RightChoice)` matches by `Refl`, and `useIdx :: Idx RightChoice -> Nat` accepts `IdxL :: Idx LeftChoice`), and never reads a clash between two types as an impossible match, because a type former is not injective (`Id Prop (Id Nat Zero Zero) (Id Nat Zero (Succ Zero)) -> Void` has no empty match, as in Lean). For the same reason an equation between two types never refines a variable unless the two sides are definitionally equal: a match on `Id Type (I a) (I b)` for a data type `I`, on `Id Type (List a) (List b)`, `Id Type (a -> b) (c -> d)`, `Id Type (f a) (g b)`, or a constructor pattern `MkFam a` against `Fam (List b)` fails with `Dependent elimination failed: a match cannot solve the equation`, in a case, a clause, a lambda, a `where` function, a pattern guard and a nested pattern alike. With an impredicative `Prop` the injectivity of a type former is Hur's paradox, which gives a closed `Void`; the Core gate used to be the only thing that refused it, and it still agrees, because the Core eliminates with an explicit motive and never solves an equation. Data constructors stay injective and disjoint (`Id Nat (Succ m) (Succ n)` gives `m = n`), and unification that solves a metavariable is inference, so it still decomposes types. A pattern variable that repeats a name in one clause or branch shadows the earlier one. The Core computes the integer operations of the elaborator (`+`, `-`, `*`, `div`, `mod`, powers, negation and the comparisons) on literals, so `Id Int (2 + 3) 5` checks by `Refl Int 5` in both; an operation outside that family (floats other than the change of the sign, arrays) is not computed by the Core, and `check --core` says so in a sentence instead of printing a raw mismatch. A comparison between two unfoldings of a recursive function costs time linear in the size of the terms: functions and stuck cases are compared up to proof irrelevance by a walk that never unfolds. `byRun` evidence is itself an identity proof and is erased: the run needs a closed expression, so it never starts from an assumed hypothesis. The only closed identity between values that are not definitionally equal is the one `Quot.sound` gives between two classes. Lean's compiler is not safe here: it compiles a cast along `h : Nat = String` to the identity, so `#eval` of that cast under an axiomatic `h` makes the Lean process segfault (checked with Lean 4.37.1). Ambiguos has one axiom, `Quot.sound`, which only relates two classes of a quotient and never two types (a lift into a type of types needs a respect proof of `Id Type A B` first), so a closed program still cannot obtain such an `h`, and an open term that mentions one stays stuck in conversion and is not run.

Quotient types. `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and `Quot.sound` are built-in constants, like `Id`, `Refl` and `J`: they are reserved words (`Quot.mk` is one token, so none of the five names can be defined, and a module qualifier `Quot` cannot reach a member called `mk`, `lift`, `ind` or `sound`), they take the type they range over as their first explicit argument, and the Core states their signatures itself (`Core.Check.quotientSignature`) instead of trusting the elaborator. Supported universes: the carrier `A` is a type in any universe (`Type`, `Type 0`, `Type 1`, ...) and `Quot A r` lives in the universe of `A`; the relation always returns `Prop`; the target `B` of a lift is a type of any universe or `Prop`; the motive of `Quot.ind` is `Quot A r -> Prop`. A carrier that is a proposition (`Quot (Id Nat Zero Zero) r`, a definition that stands for one, a variable `p :: Prop`, or a function into a proposition) gives a quotient in `Prop`, as in Lean (`Quot r : Prop` for `r : P -> P -> Prop`): its members are proofs, so two of them are definitionally equal by proof irrelevance (the elaborator reads `Quot A r` as a proposition when `A` is one, `TypeChecker.Irrelevance.isProposition`, and the Core infers the sort from the signature), a lift out of it returns data or a proof (`Quot.lift P r Nat (\\p -> 7) h q`, and the lift on the class of any proof gives the same result), and `Quot.sound` and `Quot.ind` hold over it. The restrictions on proofs are untouched: the function given to a lift still cannot match on a proof of a proposition with several constructors, so a quotient does not give a way to read a proof. The strict evaluator and the compiler never evaluate the element of such a class, since it is a proof (`TypeChecker.ProofErasure.proofClassMaker`). A `case` on a member of a quotient accepts a variable or a wildcard pattern, which reads nothing, as in Lean, and refuses a constructor pattern with `Cannot pattern match on non-data type`. There is no universe polymorphism, so an unapplied `Quot` ranges over the lowest universe and a hole for a carrier is read at the lowest universe, as for `Id`. The lift has the one computation rule and nothing else computes: the Core contracts `Quot.lift A r B f h q` to `f a` only when `q` reduces to `Quot.mk A r a`, so a lift on a variable, on a stuck term or on a class moved along `Quot.sound` stays stuck, and the respect proof is never looked at, so two lifts that differ only in their respect proofs are definitionally equal. A class cannot be taken apart: a `case` on a class with a constructor pattern is refused, and `Quot.mk` is not a constructor of data, so a match never solves `Quot.mk a = Quot.mk b` (`Dependent elimination failed`), never takes a class apart to refine `a` or `b`, and never reads a clash between two classes as an impossible match, including when a class is an index of a family (`Tag (Quot.mk r False) -> Void` has no empty match, because `Tag (Quot.mk r True)` can be cast to it along `Quot.sound`). `Quot.sound` is the first axiom of the language. It breaks the earlier rule that a closed identity proof has definitionally equal ends, so every rule that read the ends of a proof was checked again: `J` and a `Refl` match reduce K-like only when the ends are definitionally equal (`Quot.mk a` and `Quot.mk b` are not, so the elimination along `Quot.sound` stays stuck, as in Lean's kernel); a match on `Refl` is accepted only when the two ends are solved by substituting a variable or by the constructors of data, and an index clash is absurd only between constructors of data; the evaluator behind the elaborator keeps a `Refl` match on a proof from `Quot.sound` stuck instead of trying the next branch; the strict evaluator never evaluates the respect proof, the soundness proof or the relation, and its `J` returns the base case without reading the proof, which is sound for `byRun` because for a closed boolean `J` along any identity equals its base case propositionally (induction on the proof with the heterogeneous equality of Lean's `eq_rec_heq`), while the Core keeps the term stuck. The same holds in the native compiler, which erases every cast to its base case as Lean's compiler does. A lift on a class is therefore computed by `ambiguos compile`, `ambiguos run`, the REPL and `byRun` even when the class was moved along `Quot.sound`: `run` and the REPL evaluate in an environment that erases identity casts (`TypeChecker.Types.runtimeEnvironment`, which evaluates every definition again with `J` as a function that returns its base case, and lets a match on `Refl` that names nothing apply to a proof from soundness), as the compiler and Lean's `#eval` do, while conversion in `check` keeps the same term stuck. The trust footprint (`check --trust`) lists, for each axiom (`propext`, `Quot.sound`), the definitions that depend on it: a name depends on an axiom when its type, its value, its witness, its data or record declaration or the default methods of its class mention the axiom or another dependent, followed through every name of the context including the prelude, so a definition that reaches an axiom through a prelude theorem is listed (only names outside the prelude are printed). Missing compared with Lean: `Classical.choice` (out of scope), implicit arguments for the carrier, the relation and the endpoints, and universe polymorphism. Every partial application of the constants compiles: an unapplied `Quot.mk A r` is the identity function and a lift missing its class is a function of it. An empty match on an identity between data that contain classes (`Id (Pair Bool (Quot A r)) (True, x) (False, y) -> Void`) is accepted by the elaborator only, because the Core has no form for an empty match on an identity, as for `Id Bool True False`.

Propositional extensionality. `propext :: {p q :: Prop} -> (p -> q) -> (q -> p) -> Id Prop p q` is the second axiom of the language, with the type Lean gives it (`(p ↔ q) → p = q`) written over two implications, so no `Iff` is needed in the prelude. It is a reserved word, like the quotient constants, so it cannot be defined or hidden, and the Core states its signature itself (`Core.Check.axiomSignature`), so no lowered context can add an axiom of its own. Nothing computes with it, in the elaborator or in the Core: a term built from `propext` is a stuck application, two identifications are equal by proof irrelevance, and `J` along `propext f g` reduces only by the K-like rule, when both ends are already definitionally equal, so a cast between two different propositions stays stuck (`Id Bool (tagBool (castTagged TaggedTruth)) True` is not provable by `Refl`, as Lean's `rfl` and `decide` fail on the same term, while `byRun`, `run` and `compile` return the base value because they erase every cast). Canonicity at `Bool` is therefore lost for closed terms that cast along it, as in Lean. A match never decomposes an identification of propositions (`Id Prop (a -> b) (c -> d)` gives `Dependent elimination failed`, and an empty match on `Id Prop Truth (Id Nat Zero Zero)` is non-exhaustive), because a type former is not injective. The strict evaluator and the compiler never evaluate a proof from `propext` or its arguments.

Runtime erasure follows the same sort test. A value is a proof when its type lives in `Prop`: a datatype declared in `Prop`, a family of them, a variable whose declared kind is `Prop`, or a function into one. An identity type is a proposition, so identity evidence is erased like any other proof. In the native compiler (`Compiler.LIR.Erase`), `classifyType` reads the sort from the context, so a proof argument takes a unit slot, a proof field of a constructor takes no storage, and a definition of a proposition has no body. A `case` on a proof of a proposition with one constructor runs its only branch and binds the fields as erased proofs; a data field fixed by an index (`data Holds :: Nat -> Prop where MkHolds :: (n :: Nat) -> Holds n`) is not stored, so matching it with a wildcard or with a name the branch never uses compiles, while a branch that reads the field (`MkHolds n -> n`) is refused with a plain diagnostic that names the field and the constructor, not as an internal compiler failure. In the strict evaluator used by `byRun`, `TypeChecker.ProofErasure` rewrites the expression and every reachable global once, in the scope of the binders around each written type, so that a binder whose type is a proposition carries a marker. The evaluator then binds such a binder, a let or `where` definition of a proposition, a proof field of a constructor and a global proof to the proof value without evaluating the argument or the definition, and applying a proof evaluates nothing. The proof value can be matched only by a variable or wildcard and by the constructor of a one constructor proposition; each proof field is again a proof, and each data field is a field that cannot be read: a wildcard or a name accepts it and the branch runs as long as it never uses the name, while using the name, or matching a constructor or literal against it, fails the run (`cannot inspect an erased value`). Every other pattern, literal or primitive on a proof fails the run too, so an erased proof never chooses a branch the kernel would not choose. The older erased value (types, `Abort`) still fails every match, including a wildcard. Because proofs are never run, a `byRun` whose only divergence or failure sits inside a proof now succeeds (a `partial` function from a proof to a proof, or a diverging term in a proof argument, is never entered); this is what Lean's compiler does, which erases proofs before code generation, whereas Lean's kernel may still unfold a proof when it reduces a term. The classification never looks at the shape of a term: a binder with no written type, a pattern variable and a variable whose kind is unknown are read as data, which only means the proof is evaluated as before. Known gaps: a branch that uses a data field fixed by an index (`MkHolds n -> n`, `Succ n`, or passing it as an argument) stays refused by `byRun` and by `compile`, although `run` and Lean accept it; and a proof stored in a `where` function written without a signature is only erased when its parameter type is written.

Sizes and termination. An argument of a recursive call is smaller only when a recursor says so. A parameter has a size when its declared type, in weak head form and before any match refines it, is a datatype or `Int`; a value of a type variable has none, because an equation between types (`propext`, or a hypothesis `Id Type a b`) may identify a type of small values with a type of large ones. A field is smaller than the value that holds it when the declaration of its constructor gives it the datatype itself or a partner of its mutual group, and every step of a nested pattern must be such a field. A field whose declared type is a parameter (`x` in `x : xs`) is only carried along. An `Int` above a literal, which a comparison has to show, gets smaller by a positive literal. One function must decrease in some lexicographic order of its explicit parameters, and a mutual group by the size-change principle. The elaborator (`TypeChecker.RecursiveFields`, `RecursiveCalls`, `SizeChange` and `Termination`) and the Core (`Core.Termination`, size change for every clique, implicit parameters included) decide this separately, and the Core takes nothing from the elaborator. Lean accepts two things that are refused here: a function field that returns a partner of the mutual group instead of the datatype that declares it, and recursion on a measure given by the user, for which `wellFoundedFix` is the way.

Names of variables. A variable is known by a number, never by its spelling, and two variables that can be seen at once never share one. The numbers come from three ranges: `SourceResolution` gives even numbers to the binders of a text, the elaborator takes odd numbers from a supply that only grows, and every binder of a stored or renamed term has a negative number. A variable in scope is therefore even or odd, and no binder of an imported signature or of an unfolded definition can capture it. A binder of the text keeps its number the first time the elaborator enters it and gets a new one when a copy of the text is checked. A checked pattern also names the fields that the program leaves out, and a declaration that would leave a variable unbound is refused. The Core has no names: it counts binders, so it is a separate check of all this.

Impossible matches. A match needs no branch for a constructor whose indices clash with those of the matched value: two different constructors of data, two different literals, or data that would be a part of itself (`Id Nat n (Succ n)`). None of these arguments goes through a proof, because all proofs of a proposition are equal. The Core has no such rule and asks for an alternative for every constructor.

Structural recursion through a function field. A definition may call itself on the result of applying a field of the matched value, when the field is a function whose result is the datatype that owns the constructor (`Branch :: (Nat -> Tree) -> Tree` and `depthOf (Branch children) = Succ (depthOf (children Zero))`). The result is a child of the matched value for any arguments, so it is smaller, and strict positivity of the datatype keeps that sound. The elaborator and `Core.Termination` each read the flags from the constructor types, with the type of a field read through its weak-head form, and each requires the result to be the owning datatype; a function field that returns another datatype, a type variable or an unrelated type gives no decrease. Rebuilding the value from its fields is not a decrease. This is the rule that lets the accessibility predicate of the prelude be eliminated by an ordinary recursive definition. The type of a field is read through its weak-head form, so `data Over1 = Go1 (Over Over1)` with `Over x = Nat -> x` counts as a function field in the elaborator and, separately, in the Core (Lean's recursor reduces the field type the same way); a field that unfolds to a function into another datatype gives no decrease, and a stuck computation or a `partial` definition is never unfolded.

Data declarations against Lean. A constructor may not mention the datatype, or a partner of its mutual group, in the arguments of the type it returns (`Self (Self p)`), nor may a datatype occur in its own kind: an index of that form states an equation between a type and a part of itself, which `propext` turns into a proof of `Void`. The elaborator reads the arguments as written, and the Core refuses every name that needs the datatype to be declared first (`Core.DeclarationOrder`). The members of a mutual group must live in one sort, so a proposition and data cannot need each other. A parameter that changes in a field which holds a member of the group (`Nest (Pair a a)` inside `Nest a`), or that a partner does not have, counts as an index, and so does every parameter after it: each constructor holds it as a field, so its type must fit in the universe of the datatype. `data Nest (a :: Type) :: Type` is therefore refused, and `data Nest (a :: Type) :: Type 1`, a parameter in `Nat`, and any parameter of a proposition are accepted. Lean asks the program to write such a parameter after the colon, and has the same universe rule for it there. Both checkers compute the fixed parameters on their own (`TypeChecker.UniformParameters`, `Core.DatatypeGroup`). A nested occurrence (`List Rose` inside `Rose`), which Lean accepts, is refused.

Accessibility and well founded recursion. The prelude declares `data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Prop` with the constructor `AccIntro :: (x :: a) -> ((y :: a) -> r y x -> Acc a r y) -> Acc a r x`, the recursor `accRec` (recursion over a proof into any `c :: a -> Type`), `accInv`, `WellFounded a r = (x :: a) -> Acc a r x` and `wellFoundedFix`, which are Lean's `Acc`, `Acc.rec`, `Acc.inv`, `WellFounded` and `WellFounded.fix`. They are ordinary definitions and nothing about them is trusted from the elaborator. `Acc` is a datatype in `Prop`, so it eliminates into `Type` by the rule for a syntactic subsingleton (its data field is fixed by the index and its other field is a function into proofs), and `accRec` is the structural recursion through a function field described above, whose termination `Core.Validate` checks itself. A match on a proof of `Acc` computes only when the proof is built with `AccIntro`, as in Lean: a variable, a stuck term or a `partial` constant stays stuck and no K-like rule applies, because the constructor has a field. Two proofs of one accessibility are equal by proof irrelevance. A run (`byRun`, `run`) and the compiler erase the proof: the argument of type `Acc ...` is never evaluated, a match on it takes its only branch without reading it, and the recursive call is on the data, so a looping `partial` proof is never run. Reading the data field of the constructor out of a proof (`accIndex (AccIntro y _) = y`) is accepted by the kernel, where it computes to the index, but a run stops with `cannot inspect an erased value` and the compiler refuses it, so no boolean can depend on it. The same holds for `ambiguos run` and the REPL, for every proposition with one constructor and every place a proof can reach (an argument, a constructor field, a `let`, a `where`, a scrutinee, a match on `Refl`): a match on such a constructor takes its fields from the declaration and never evaluates the proof, so a looping `partial` proof of `Acc` or of a conjunction does not hang a run. A field of a skipped proof that is fixed by an index has no value in a run, so `accIndex four (natAcc four)` stops with `a run cannot read a field of a proof` and is never printed as a number. The check of the checker keeps reading every proof. What `byRun` accepts agrees with the logic: a run computes by the equation of the functional, which holds for any proof of well foundedness, and a closed proof of `Acc` for a relation that is not well founded cannot be built (a definition that loops is not structural, a `partial` one needs a witness of its own type, and an assumption is not closed). Example: `NatLt y x = Id Bool (greaterThan x y) True` with a proof `natLtWf :: WellFounded Nat NatLt` by recursion on the number, and `half = wellFoundedFix natLtWf halfStep` where `halfStep (Succ (Succ k)) rec = Succ (rec k (twoAbove k))`; `half four` reduces to `Succ (Succ Zero)` by `Refl`, `byRun (isTwo (half four))` checks, and `run` and `compile` agree (the code is in `test/WellFoundedTests.hs`). Recursion on the number beside a match on the proof is accepted in both layers, as in Lean: `accDepth Zero (AccIntro _ h) = Zero; accDepth (Succ k) (AccIntro _ h) = Succ (accDepth k (h k (oneAbove k)))` and the form `accDepth x (AccIntro _ h) = case x of ...` check with `check --core`. A column of a clause list whose declared type mentions an earlier column (`Acc a r x` mentions `x`) is matched first, so the index is still a variable when the proof is matched. The Core's size analysis follows an argument through a match that is applied to it. Known limit: the written order `case x of Succ k -> case acc of AccIntro _ h -> ...` is refused by the Core, because the lowering of a match on an indexed family needs a variable index. Differences from Lean: the type `a` and the relation are explicit arguments of `Acc`, the motive ranges over the lowest type universe because there is no sort polymorphism, so there is no recursor into `Prop`, the names are `AccIntro`, `accRec`, `accInv` and `wellFoundedFix` rather than dotted names, and there is no `WellFounded.fix_eq` theorem and no `propext`. The Core stops a long unfolding of a well founded recursion with the budget sentence (`comparing two terms used up the conversion step budget`): `half` of 40 does, `half` of 10 does not; the elaborator's own conversion is not bounded by that budget.

Shared globals and the unrolling bound. The strict evaluator behind `byRun` evaluates a global definition once per run and shares its value; a function is shared as its closure and applied at every use. Every read of a global takes one step, so a recursion through globals still ends at the step budget, and a global whose body needs its own value fails at once with a message that names it. A run reports two counts. The work is what the budget limits. The unshared steps are what a run that evaluates a global at every use would have taken: reading an evaluated global adds the steps its body took to this count only, so it equals the count of the evaluator before sharing was added, and it can be exponentially larger than the work. The finite unrolling argument for a `byRun` fact (the fact holds for every unrolling `k` larger than the number of strict steps) is stated for the run that evaluates every use, so `check --trust` prints `k >= N+1` with `N` the unshared count. The work of a sharing run is not a valid value of `N`: it is smaller whenever a global is reused, and nothing here proves that it bounds the depth of the unshared unfolding, so no bound in terms of the work is claimed. Separate runs share nothing.

### Module Map

| Path | Responsibility |
| :--- | :--- |
| `src/Automata/` | Regular expression parser (`Parser.hs`), AST (`Types.hs`), Thompson NFA (`NFA.hs`), and subset-construction DFA compiler (`DFA.hs`). |
| `src/Lexer.hs`, `src/Layout.hs` | DFA-driven lexical scanner (`Token`, `SourcePos`) and Haskell-style offside layout pass (`insertLayout`). |
| `src/Parser.hs`, `src/Parser/` | Entry points (`parseProgram`, `parseExpression`), parser monad & fixity table (`Monad.hs`), expressions (`Expr.hs`), patterns (`Pattern.hs`), declarations (`Decl.hs`), sugar normalisation (`Normalize.hs`), and source-annotated errors (`Error.hs`). |
| `src/SourceResolution.hs` | Gives every bound variable a number of its own, in ranges that never meet: even for a source text, odd for the elaborator, negative for stored and renamed terms. |
| `src/FloatLiteral.hs`, `src/LiteralSemantics.hs` | The float literal, equal by its bits, and the rules that all evaluators share for literal patterns, characters and large integers. |
| `src/PatternMatch.hs` | Compiles multi-equation clauses, nested patterns, guards, and `where` blocks into core `Lambda`/`Case` trees. |
| `src/TypeChecker.hs`, `src/TypeChecker/` | Bidirectional checking/synthesis (`Elaboration.hs`), metavariable store (`Meta.hs`), universe constraint solver (`Universe.hs`), higher-order/index unification & deferred instance resolution (`Unify.hs`), operator elaboration (`Operators.hs`), exhaustiveness & positivity checks (`PatternCheck.hs`), interactive `:split` (`CaseSplit.hs`), mutual groups (`Mutual.hs`), size-change termination (`Termination.hs`, over `RecursiveFields.hs`, `RecursiveCalls.hs` and `SizeChange.hs`), diagnostics (`Diagnostics.hs`), and declaration checkers (`Declarations/`). |
| `src/Evaluation.hs`, `src/Evaluation/` | Glued NbE semantic domain (`Value.hs`), primitive evaluators & `IO` runner (`Primitive.hs`), evaluator (`Eval.hs`), single-pass de Bruijn level quotation (`Quote.hs`), the analysis of a block of local definitions (`LocalBlock.hs`), the sort of a type given as a value (`TypeSort.hs`), and definitional equality (`Equality.hs`). |
| `src/Substitution.hs`, `src/Substitution/` | Free variable analysis (`FreeVariables.hs`), capture-avoiding substitution (`Substitute.hs`), and alpha-equivalence (`AlphaEquivalence.hs`). |
| `src/Core/` | Independent explicit Core syntax, bidirectional checker, data/namespace/positivity validation, dependent case checking, normalization helpers, the untrusted surface-to-Core adapter, and the proposition trust gate (`Gate.hs`). |
| `src/Compiler/` | Erasure to executable LIR; LIR/LCNF syntax, evaluators and linters; ANF lowering, closure conversion, calling conventions, bounded optimization, reachability, ownership/RC insertion and linting, LLVM emission, and compiler-driver orchestration. |
| `rts/` | Packaged C99 native launcher/runtime: tagged values, constructors, PAP application, BigInt/float/string primitives, IO, reference counting, and reset/reuse support. |
| `src/AST.hs`, `src/Diagnostics.hs`, `src/Pretty.hs`, `src/Module.hs` | Surface AST, source spans, fixity-aware pretty-printer/formatter, and transitive module loader (`qualified`, `as`, selective, `hiding`). |
| `app/Main.hs`, `app/Repl/` | CLI entrypoint (`check`, `compile`, `format`, `run`, REPL) and interactive Haskeline shell (`Commands.hs`, `Completion.hs`, `Display.hs`, `Input.hs`, `Load.hs`, `State.hs`, `Statement.hs`). |

### Known limits of the kernel and the Core

These are refusals where Lean accepts the program; none of them makes the checker accept a false statement.

- No unit eta: `unitEta :: (u :: Unit) -> Id Unit u Unit` is refused, because `u` and `Unit` are not definitionally equal for a variable `u`.
- No positivity through another datatype: `data Rose = Node (List Rose)` is refused as not strictly positive (a nested inductive type), because the check unfolds definitions but does not look into the arguments of other datatypes.
- The Core cannot read a `partial` local definition: it has no value that the Core may use, and the elaborator keeps no proof that its type has a member. Such a program is refused with `the core cannot read this branch of a match`; a `partial` definition of its own at the top of the file is read. A recursive local function that is total is read as a definition of its own, which takes the variables that it captures as its first arguments and is called `go in f` in messages (`Core.Lift`). A local function inside a recursive local function that calls the outer one is refused, because the outer one is then an argument whose calls the Core cannot follow.
- A recursive method of an instance with parameters (`instance Depth a => Depth (List a)`) is not shown to terminate by the Core: only a constant that builds the dictionary of a class has its fields read as definitions of their own, and an instance with parameters is a function.

---

## Included Examples & Test Suite

### Example `.amb` Programs

- [`prelude.amb`](prelude.amb) — Standard data types (`Unit`, `Bool`, `Ordering`, `Nat`, `Pair`, `Either`, `Maybe`, `List`, `Dec`), type classes (`Eq`, `Ord`, `Add`, `Sub`, `Mul`, `Div`, `Neg`, `Semigroup`, `Monoid`, `Concat`, `Functor`, `Monad`), equality combinators (`symmetry`, `transitivity`, `cong`, `transport`), list utilities, and `IO` primitives.
- [`wellfounded.amb`](wellfounded.amb): recursion on a natural number measure (`measureFix`, `measureFixEq`, `MeasureLt`), computing by reflexivity without axioms and proving its unfolding equation from `Quot.sound`.
- [`bindings.amb`](bindings.amb) — Dependent induction proof of right identity for Peano addition (`additionZeroRight :: (x :: Nat) -> Id Nat (addition x Zero) x`).
- [`filter.amb`](filter.amb) — Higher-order list filtering, `partition`, `takeWhileP`, `dropWhileP`, and `count`.
- [`chuddy.amb`](chuddy.amb) — Polymorphic `lastElement` via list pattern matching and `partial fibonacci` using guarded equations.

### Building Warning-Free and Running Tests

```sh
# Build all targets (must stay free of warnings)
nice -n 19 cabal build all -j1 --ghc-options=-j1

# Run the full test suite (recommended memory & timeout caps)
T=$(cabal list-bin ambiguos-test)
bash -c "ulimit -v 2500000; timeout 120 $T +RTS -M1g -RTS"
```

The test suite (`test/Main.hs`) exercises:

- **Syntax & Parser Tests** (`test/SyntaxTests.hs`) — DFA/NFA lexing edge cases, layout rules, declarations, round-trip formatting of `prelude.amb`, `filter.amb`, `chuddy.amb`, and `bindings.amb`, and tab completion.
- **Evaluation Tests** (`test/EvaluationTests.hs`) — NbE normalisation, glued conversion, primitive operations, `J` reduction, and `case` evaluation.
- **Inference & Proof Assistant Tests** (`test/InferenceTests.hs`) — Constraint generalisation, typed holes, `:split` refinement/pruning, glued mismatch diagnostics, and `IO` execution.
- **Regression Suite** (`test/Regressions.hs`) — Table-driven `Evaluates`, `Total`, `Accepts`, `Rejects`, and `RejectsExpression` probes across type classes, superclasses, records, mutual recursion, indexed families, modules (`test/fixtures/`), and termination.
- **Core, Compiler & Runtime Tests** (`test/Core*`, `test/Compiler*`, `test/RuntimeTests.hs`) — Independent Core rejection/normalisation, NbE/LIR/LCNF/native differential checks, IR linting and optimization shape tests, LLVM verification/execution, C99 ABI, ownership simulation, RC balance, sanitizer, and constructor-reuse coverage.
- **Quotient Tests** (`test/QuotientTests.hs`, `test/CoreQuotientTests.hs`): signatures, the lift computation rule, carriers that are propositions, respect proofs, induction into propositions, stuck casts along `Quot.sound`, matches that must not take a class apart, classes in index positions, `byRun` over lifts, the strict evaluator and the compiler, and the Core's own checks of every constant.
- **Propext Tests** (`test/PropextTests.hs`, `test/CorePropextTests.hs`): the signature stated by the Core, identifications that are accepted and refused, the stuck cast, matches that must not take an identification apart, the strict evaluator and the compiler.
- **Shared Global Tests** (`test/SharedGlobalTests.hs`): one global used twice is evaluated once, the budget limits the work exactly, recursion through globals ends at the budget, a global that needs its own value is reported, runs share nothing, and the facts of `byRun` carry the unshared count.
- **Function Field Tests** (`test/FunctionFieldTests.hs`, `test/CoreFunctionFieldTests.hs`): recursion through a function field is accepted by the elaborator and by the Core, and rebuilding the value, a field that returns another type, shadowing and negative occurrences are refused; strict and compiled runs agree.
- **Well Founded Tests** (`test/WellFoundedTests.hs`): `Acc`, `accRec`, `WellFounded` and `wellFoundedFix` in the kernel, in `byRun`, in a strict run and in compiled code, attacks with false or partial accessibility proofs, data hidden in a proof, a proof of the wrong relation, and the budget sentence.
- **Measure Fix Tests** (`test/MeasureFixTests.hs`): `wellfounded.amb` (`measureFix`, `measureFixEq`, `MeasureLt`) with double recursion, dependent and function result families, `half 80` by `Refl`, trust footprint isolation (`Quot.sound` only for the equation, none for `measureFix`), namespace hygiene, and agreement across `run`, `byRun`, strict, LIR, and native execution.
- **Access Fix Tests** (`test/AccessFixTests.hs`, `test/CoreAccessFixTests.hs`): `Acc.fix` and `Acc.fixEq` signatures, standard `Acc` validation in both checkers, stuck conversion, trust footprint tracking, runtime evaluation by functional in `run`, `byRun`, strict stepping, LIR erasure, and native executables, interactive printing under binders, and rejection of unjustified assumptions and cyclic proofs.
- **Proof Conversion Tests** (`test/ProofConversionTests.hs`, `test/CoreProofConversionTests.hs`): a closed proof whose reduction never ends, compared with another proof in every place that compares two terms, each under a time limit; the eliminators that must still compute on data; and the same questions asked to the Core alone on terms built by hand.
- **Termination Tests** (`test/TerminationTests.hs`, `test/CoreTerminationTests.hs`): recursion on a value of a variable type, on a field declared with a parameter, behind a local function, an instance or a partner, refused with the position and the reason, beside the recursions that must stay accepted; and the analysis of the Core alone on environments built by hand.
- **Alpha Equivalence Tests** (`test/AlphaEquivalenceTests.hs`): every form that binds two variables at once, compared and substituted with every choice of small numbers for them, and the fields of a pair in the elaborator.
- **Bounded Arithmetic Tests** (`test/BoundedArithmeticTests.hs`): products, powers and folds that are too large for one step, in the kernel, in the Core, in a run and in programs.
- **Branch Order Tests** (`test/BranchOrderTests.hs`): matches where an earlier branch fits as well, read by the elaborator, by `byRun`, by the lowering alone and by the rules of the Core alone.
- **Shared Name Tests** (`test/SharedNameTests.hs`): datatypes that share their name with a constructor, in equations between types and between values.
- **Run Fact Tests** (`test/RunFactTests.hs`): runs in a branch that assumes something about a global, and recorded runs that nobody made, which the Core has to repeat.
- **Core Budget Tests** (`test/CoreBudgetTests.hs`): the option that raises the step budget of the Core, in the gate and across an import, and a false statement that stays refused with it.
- **Float Literal Tests** (`test/FloatLiteralTests.hs`): equality and order of float literals by their bits, on zeros, values that are not a number and neighbours, and in sets, maps and patterns.
- **Clause Meaning Tests** (`test/ClauseMeaningTests.hs`): clauses, cases and runs that must agree on the two zeros and on a guard that is called `otherwise` and is false, and run facts that the Core computes to false.
- **Core Local Recursion Tests** (`test/CoreLocalRecursionTests.hs`): recursive local functions that the Core reads as definitions of their own, and those that it must refuse by itself.
- **Local Definition Tests** (`test/LocalDefinitionTests.hs`): functions whose local definitions captured different values, which must never be equal, through the elaborator alone.
- **Metavariable Scope Tests** (`test/MetavariableScopeTests.hs`): holes and implicit arguments that would leave the branch or the declaration they were made in, through the elaborator alone.
- **Core Term Tests** (`test/CoreTermTests.hs`): substitution in the Core against the textbook definition, on a few thousand open terms.
- **Reader Agreement Tests** (`test/ReaderAgreementTests.hs`): random closed terms with values at the edges of each type, whose value the kernel, the Core and a run have to share with a small semantics that is written apart from them.
- **Operator Meaning Tests** (`test/OperatorMeaningTests.hs`): operators that a program declares itself, as functions and as methods, in every way to write a use, by computation and by a run.
- **Primitive Quote Tests** (`test/PrimitiveQuoteTests.hs`): every primitive operation, whole and partly applied, written back from its value with the hidden arguments of its type.
- **Core Conversion Operation Tests** (`test/CoreConversionOperationTests.hs`): operations on characters, texts, truth values and natural numbers, with one value for the kernel, the Core and a run.
- **Core Index Equation Tests** (`test/CoreIndexEquationTests.hs`): matches at built indices and on equations between built values that the Core has to read and compute, with wrong bodies that it has to refuse alone.
- **Core Void Case Tests** (`test/CoreVoidCaseTests.hs`): matches without branches on the empty type that the Core has to read, and the same match on types with values that it has to refuse.
- **Core Nested Case Tests** (`test/CoreNestedCaseTests.hs`): matches with nested patterns, named patterns and guards that the Core has to read, compute and refuse without the elaborator.
- **Core Text Tests** (`test/CoreTextTests.hs`): matches on a text by the constructors of lists and comparisons of texts with cells, by the rules of the Core alone and by both checkers.
- **Text Index Tests** (`test/TextIndexTests.hs`): a text as an index of a family or an end of an identity, against cells with known and unknown parts, each with a time limit.
- **Stuck Match Tests** (`test/StuckMatchTests.hs`): every form of pattern against every kind of value that is not known yet, in a match, in a guard and in a run, and the equations that would follow from taking the wildcard.
- **Character Tests** (`test/CharacterTests.hs`): the surrogate code points, in character and text literals, made from a number, in a list that is kept as a text, and as a literal of the Core.
- **Builtin Data Tests** (`test/BuiltinDataTests.hs`): literals, primitive operations, `byRun` and operators over datatypes and classes that take a standard name with another declaration, on source text for the elaborator and on environments built by hand for the Core.
- **Prelude Trust Tests** (`test/PreludeTrustTests.hs`): libraries that take the file name of the prelude, in the same and in another directory, an axiom that such a library uses, and programs that depend on a decision of the real prelude through a type, a value, a declaration, an instance or a recorded fact.
- **Datatype Group Tests** (`test/DatatypeGroupTests.hs`): parameters that change in a field, behind a definition, in the result of a function and in a partner, members of different sorts, and the forms that stay valid, refused by the elaborator on source text and by the Core on environments built by hand.
- **Declaration Order Tests** (`test/DeclarationOrderTests.hs`): a datatype in the arguments of its own result, plainly, behind other constructs and through a mutual partner, and in its own kind, refused by the elaborator on source text and by the Core on environments built by hand.
- **Eta Tests** (`test/EtaTests.hs`): the eta rule on variables, dependent functions, partial applications, definitions, constructors and stuck terms, in an index position, under a hole, and in the proof of function extensionality from `Quot.sound`, with the near misses that must stay refused.
- **Guarded Unfolding Tests** (`test/GuardedUnfoldingTests.hs`): data declarations whose fields apply recursive functions to bound variables, parameters, records, mutual groups and quotients by recursive relations, each under a time limit, with the occurrences that must stay refused.
- **Exploit Tests** (`test/ExploitTests.hs`): every `paper/benchmarks/exploit_*.amb` is loaded and refused for the reason its name states (partial `Void`, positivity, foreign constructor result, occurs check, universe mismatch, open and unstratified `byRun`), so a probe cannot pass for an unrelated reason such as a name clash.
- **Run Proof Tests** (`test/RunProofTests.hs`): a looping proof of accessibility in an argument, a constructor field, a `let`, a `where`, a scrutinee, a match on `Refl` and a match on a conjunction does not hang a run; a field fixed by an index is reported as an error and never as a value.
- **Run Cast Tests** (`test/RunCastTests.hs`): values of several types, a function, a partial application and an action moved along `Quot.sound` are computed by a run, a match on `Refl` given a proof from soundness applies, the checker's conversion keeps the same terms stuck, and the run environment agrees with the checker's on code without casts.
- **Property-Based Suite** (`test/PropertyTests.hs`) — 22 deterministic properties (6,400 generated test cases) checking idempotence of normalisation, capture-avoiding substitution, $\alpha$-equivalence, $\beta$-soundness, definitional equality, parse/pretty round-tripping, and algebraic laws.

---

## License

MIT — see [`LICENSE`](LICENSE).
