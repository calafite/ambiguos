# ambiguos

Minimalist proof assistant and dependently typed programming language based on the Calculus of Constructions with Martin-Löf identity types and floating universes (typical ambiguity).

---

### Quickstart

Build and verify the standard prelude:

```sh
cabal build
cabal run ambiguos -- prelude.amb
```

Running without arguments starts an empty REPL session:

```sh
cabal run ambiguos
```

```text
● Verifying prelude.amb...
✓ Verified prelude.amb (<n> definitions)
  identity, id, const, flip, compose, (.), ($), not, and, (&&), or, (||),
  ifThenElse, Pair, pair, unit, Either, Maybe, List, foldr, foldl, map,
  filter, append, length, reverse, head, tail, take, drop, Nat, addition,
  multiplication, (+), (*), (^), (==), min, max
```

Numeric literals default to `Int`; `Nat` remains available explicitly for
inductive definitions and proofs.

Ambiguos interactive REPL ready.
Type expressions or 'quit' to exit.
```

---

## REPL Commands

```text
<name> = <term>              typecheck and bind a global definition
<name> :: <type> = <term>    typecheck and bind with an explicit type
<expr>                       infer type and evaluate term to normal form
:load <file>                 typecheck and load definitions from file, resetting context (alias: :l)
:add <file>                  typecheck and load definitions from file, layering onto context (alias: :a)
:reload | :r                 reload the last loaded file from an empty context
:type <expr> | :t <expr>     synthesize and print the normalized type of <expr>
:info <ident> | :i <ident>   show information about an identifier
:browse | :env               list all data types and symbols in scope with their types
:goals                       re-print unsolved goals from the most recent statement
:set +implicits | -implicits show or hide implicit arguments in output
:help | :?                   show a summary of REPL commands and syntax
:paste                       paste mode (empty line or Ctrl-D to finish)
:!<command>                  execute a system shell command
quit                         exit the interactive session
```

---

## Syntax

### Types and Universes

- `Type`: floating universe (typical ambiguity)
- `Type 0`, `Type 1`, ...: explicit universe hierarchy
- `Void`: empty type
- `Nat`: built-in Peano natural numbers
- `Id A x y`: identity type (propositional equality)

### Functions and Pi Types

- `(x :: A) -> B`: dependent function type (explicit)
- `{x :: A} -> B`: dependent function type (implicit)
- `A -> B`: non-dependent function type
- `(x y :: A) -> B`: telescope grouping
- `\x -> t`: inferred lambda abstraction
- `\(x :: A) -> t`: explicit lambda abstraction
- `\{x :: A} -> t`: implicit lambda abstraction
- `f x`: explicit application
- `f {x}`: implicit application override
- `f {{dict}}`: explicit instance argument override

### Equality and Primitives

- `Refl A x`: reflexivity, with type `Id A x x`
- `J A x P d y p`: identity eliminator
- `abort A v`: ex falso quodlibet (eliminator for `Void`)

### Literals and Sugar

- `0`, `1`, `2`, ...: arbitrary-precision `Int` literals
- `[x, y, z]`: list literal sugar
- `(x, y)`, `(x, y, z)`: tuple sugar for right-nested `Pair` values
- `(A, B)`: tuple type sugar for `Pair A B`
- `_`: elaboration hole / placeholder
- `term :: Type`: explicit type annotation
- `x + y`: infix operator application
- `let (x, y) = pairExpr in body`: tuple destructuring
- `\(x, y) -> body`: tuple-pattern lambda

Implicit arguments are hidden in normal output. Use `:set +implicits` in the
REPL when inspecting elaborated terms. Primitive arithmetic is printed with
its source operators (`a + b`, `(+) 10`) rather than internal primitive names.

---

## Examples

From `prelude.amb`:

### Symmetry of Identity

```amb
symmetryExample :: Id Nat Zero Zero
symmetryExample = symmetry (Refl Nat Zero)
```

### Congruence

```amb
congruenceExample :: Id Nat (Succ Zero) (Succ Zero)
congruenceExample = cong Succ (Refl Nat Zero)
```

### Natural Induction

```amb
additionExample :: Nat
additionExample = addition (Succ (Succ Zero)) (Succ Zero)
```

### Tuples and destructuring

```amb
addPair :: (Int, Int) -> Int
addPair = \(x, y) -> x + y

total :: Int
total = let (x, y, z) = (10, 20, 30) in x + y + z
```

### binders.amb / bindings.amb

`bindings.amb` builds on `prelude.amb` and can be loaded after it with `:add bindings.amb` or `:load` it from a prelude context:

```amb
additionZeroRight :: (x :: Nat) -> Id Nat (addition x Zero) x
additionZeroRight Zero = Refl Nat Zero
additionZeroRight (Succ k) = cong Succ (additionZeroRight k)
```

---

## Verification Pipeline

Verification proceeds in five distinct stages:

1. **Automata-driven Lexer**: Keywords, operators, and identifiers are tokenized using compiled DFAs (`Automata.DFA`).
2. **Recursive Descent Parser**: Builds surface AST expressions while recognizing primitive literals, tuples, list brackets, and telescopes (`Parser`). Every parsed expression is wrapped in source-span location info (`Located`) for rich diagnostics.
3. **Elaboration & Metavariables**: Bidirectional checking (`synthesize` / `check`) instantiates implicit arguments and solves unification constraints (`TypeChecker`). Type errors carry source spans and an elaboration trace.
4. **Weak Head Normalization**: Evaluates definitions, beta-reductions, and $\iota$-reductions on `J` (`Evaluation`).
5. **Definitional Equality**: Converts terms to normal form modulo alpha-equivalence to verify conversion rules and proof certificates (`Evaluation.equalNeutral` now correctly compares `case` branches, constructor tags, arities, bodies, and environments).

Run the regression suite with:

```sh
cabal test --enable-tests
```

---

## License

MIT
