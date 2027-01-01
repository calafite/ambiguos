# Ambiguos

[![CI](https://github.com/calafite/ambiguos/actions/workflows/ci.yml/badge.svg)](https://github.com/calafite/ambiguos/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Language: Haskell](https://img.shields.io/badge/Haskell-GHC%209.10-5e5086.svg)](https://www.haskell.org/)

Ambiguos is a small functional language in which programs and proofs are written
in the same syntax and checked by the same type checker. It reads much like
Haskell, its types can state facts about values, and it compiles to native
executables through LLVM. Every module is checked twice: once by the elaborator,
and again by a separate Core checker.

![The Ambiguos REPL](docs/repl-showcase.jpg)

## Example

```amb
import prelude

-- Proved by induction, for every x.
additionZeroRight :: (x :: Nat) -> Id Nat (addition x Zero) x
additionZeroRight Zero = Refl
additionZeroRight (Succ k) = cong Succ (additionZeroRight k)

-- Nobody knows whether this loop always ends, so it is marked partial.
partial reachesOne :: Int -> Bool
reachesOne n
  | n <= 1 = True
  | primIntMod n 2 == 0 = reachesOne (n / 2)
  | otherwise = reachesOne (3 * n + 1)

-- For one input, the checker can run it and record the result as a fact.
collatz27 :: Id Bool (reachesOne 27) True
collatz27 = byRun (reachesOne 27)

main :: IO Unit
main = putStrLn "checked"
```

A `partial` definition never unfolds inside the type checker, so `Refl` cannot
prove `collatz27`. `byRun` evaluates the closed expression instead, and
`ambiguos check --trust` lists every such fact, along with the partial
definitions and axioms that a module depends on. The papers in
[`paper/`](paper/) study when this is safe.

## Highlights

- Dependent types, with indexed families, records and `Refl` matching.
- An impredicative `Prop` with proof irrelevance, and quotient types.
- Type classes, `do`-notation, guards, layout and modules in the style of Haskell.
- Termination checking, with `partial` for general recursion.
- A REPL with typed holes (`?goal`) and type-directed case splitting.
- An independent Core checker that refuses whatever it cannot read.
- A native compiler with erased proofs and a reference-counted C runtime.

## Getting started

You need GHC 9.10 or newer and cabal-install 3.4 or newer. Native compilation
also needs `clang`; the emitted IR targets LLVM 21.

```sh
git clone https://github.com/calafite/ambiguos.git
cd ambiguos
cabal build all
```

Start the REPL with the standard prelude loaded:

```sh
cabal run ambiguos -- prelude.amb
```

Save the example above as `example.amb` in the repository root, then check, run
or compile it:

```sh
cabal run ambiguos -- check --trust example.amb
cabal run ambiguos -- run example.amb
cabal run ambiguos -- compile example.amb -o example
./example
```

To put `ambiguos` on your `PATH`:

```sh
cabal install exe:ambiguos --overwrite-policy=always
```

A file does not import the prelude by itself. Start it with `import prelude` if
it uses `Bool`, `Nat`, lists, guards, type classes or `IO` helpers.

## Documentation

| Page | Contents |
| :--- | :--- |
| [Language](docs/language.md) | A tour of the language, then a syntax and semantics reference |
| [Command line and REPL](docs/cli.md) | Subcommands, flags and REPL commands |
| [Trusted Core](docs/trusted-core.md) | What is checked, the axioms, and the known limits |
| [Architecture](docs/architecture.md) | The compilation pipeline and a map of the modules |
| [Testing](docs/testing.md) | How to build, run the tests, and what they cover |
| [Changelog](CHANGELOG.md) | Changes to the language and its tools |

Small programs to read first: [`prelude.amb`](prelude.amb),
[`bindings.amb`](bindings.amb), [`filter.amb`](filter.amb),
[`chuddy.amb`](chuddy.amb) and [`wellfounded.amb`](wellfounded.amb).

## Status

Ambiguos is an experimental research project, and active work on the kernel is
paused. The language may still change in breaking ways. The implementation
itself is not formally verified: the Lean developments below concern the
calculus in the papers, not the Haskell code. The checker also refuses some
programs that Lean accepts; see the
[known limits](docs/trusted-core.md#known-limits).

## Repository layout

| Path | Contents |
| :--- | :--- |
| `src/`, `app/` | The language implementation, and the command line and REPL |
| `rts/` | The C runtime linked into compiled programs |
| `test/` | The test suite |
| `paper/` | Papers on running opaque partial definitions, with [benchmarks](paper/benchmarks/results.md) |
| [`mechanisation/`](mechanisation/README.md) | Lean 4 mechanisation of the calculus in the papers |
| [`lean-theory/`](lean-theory/README.md) | Theorems about Lean's own type theory, over Lean4Lean |

## License

MIT. See [`LICENSE`](LICENSE).
