# Ambiguos — agent notes

## Build and test (keep resource use low: 8 cores / 7.5 GB machine)
- Build: `nice -n 19 cabal build all -j1 --ghc-options=-j1` (must be free of `-Wall` warnings)
- Test build: `nice -n 19 cabal build ambiguos-test -j1 --ghc-options=-j1`
- Run tests with a heap cap and timeout, never uncapped (a looping evaluator can exhaust RAM in seconds):
  `T=$(cabal list-bin ambiguos-test); bash -c "ulimit -v 2500000; timeout 120 $T +RTS -M1g -RTS"`
- REPL under the same caps: `timeout 60 $(cabal list-bin ambiguos) +RTS -M1g -RTS prelude.amb < script.txt`
- Tests must be run from the repository root (they load `prelude.amb`, `bindings.amb`, `chuddy.amb`, `filter.amb`, `test/fixtures/*.amb`).

## Tests
- `test/Main.hs` is a plain exitcode test. `testRegressions` is a table-driven battery (`Evaluates`, `Total`, `Accepts`, `Rejects`, `RejectsExpression` probes); it reports every failing probe before exiting.

## Layout
- `src/Lexer.hs`, `src/Layout.hs`, `src/Automata/*` — tokens, offside rule, regex → NFA → DFA used by the lexer.
- `src/Parser.hs` (entry points) over `src/Parser/{Monad,Expr,Pattern,Decl,Normalize,Error}.hs`.
- `src/Evaluation.hs` (facade) over `src/Evaluation/{Value,Primitive,Eval,Quote,Equality}.hs` — NbE kernel. Binders are quoted/compared with `binderMarker` variables; do not reintroduce environment scans.
- `src/Substitution.hs` (facade) over `src/Substitution/{FreeVariables,Substitute,AlphaEquivalence}.hs`.
- `src/TypeChecker.hs` (facade) over `src/TypeChecker/*` — `Elaboration` (synthesize/check dispatch), `Operators`, `PatternCheck`, `Unify` (incl. deferred instance resolution), `Declarations{,/Data,/Record,/Definition}`.
- `app/Main.hs` + `app/Repl/*` — REPL; commands live in one table in `Repl.Commands` (drives dispatch, `:help`, completion).
- `test/Main.hs` + `Support`, `SyntaxTests`, `EvaluationTests`, `InferenceTests`, `Regressions`.

## Conventions
- Commits: `feat|refactor|fix|chore|style: short description`, one per area.
- Explicit export and import lists, 4-space indentation, descriptive camelCase names.
