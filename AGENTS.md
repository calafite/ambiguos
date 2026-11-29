# Ambiguos — agent notes

## Build and test (keep resource use low: 8 cores / 7.5 GB machine)
- Build: `nice -n 19 cabal build all -j1 --ghc-options=-j1` (must be free of `-Wall` warnings)
- Test build: `nice -n 19 cabal build ambiguos-test -j1 --ghc-options=-j1`
- Run tests with a heap cap and timeout, never uncapped (a looping evaluator can exhaust RAM in seconds):
  `T=$(cabal list-bin ambiguos-test); bash -c "ulimit -v 2500000; timeout 120 $T +RTS -M1g -RTS"`
- REPL under the same caps: `timeout 60 $(cabal list-bin ambiguos) +RTS -M1g -RTS prelude.amb < script.txt`
- Always invoke `$(cabal list-bin ambiguos)` when testing CLI subcommands (`check`, `format`, `run`); a bare `ambiguos` on `$PATH` may be an older installed binary (`cabal install exe:ambiguos --overwrite-policy=always` updates `~/.local/bin` / `~/.cabal/bin` when requested).
- Tests must be run from the repository root (they load `prelude.amb`, `bindings.amb`, `chuddy.amb`, `filter.amb`, `test/fixtures/*.amb`).

## Language & module gotchas
- Standalone `.amb` files start from `emptyContext` and do not implicitly import `prelude.amb`. Any file or example using `Bool`, guards (`| cond = ...`), `if ... then ... else ...`, `otherwise`, `List` helpers, `IO`, or type classes must start with `import prelude` (otherwise guards/ifs fail with `Cannot pattern match on non-data type: Bool`).
- Stage explicit file paths (`git add <files>`) rather than `git add -A` so local scratch `.amb` files in the repo root are never swept into commits.

## Tests
- `test/Main.hs` is a plain exitcode test. `testRegressions` is a table-driven battery (`Evaluates`, `Total`, `Accepts`, `Rejects`, `RejectsExpression` probes); it reports every failing probe before exiting.

## Layout
- `src/Lexer.hs`, `src/Layout.hs`, `src/Automata/*` — tokens, offside rule, regex → NFA → DFA used by the lexer.
- `src/Parser.hs` (entry points) over `src/Parser/{Monad,Expr,Pattern,Decl,Normalize,Error}.hs`.
- `src/Evaluation.hs` (facade) over `src/Evaluation/{Value,Primitive,Eval,Quote,Equality}.hs` — NbE kernel using de Bruijn levels (`NLevel`) for quotation/definitional equality, glued evaluation (`VGlued`) to keep folded definitions in types and diagnostics, and real weak-head normal form (`evaluateWeakHeadNormalForm`) that stops without reducing under binders or forcing nested glued thunks.
- `src/Substitution.hs` (facade) over `src/Substitution/{FreeVariables,Substitute,AlphaEquivalence}.hs`.
- `src/TypeChecker.hs` (facade) over `src/TypeChecker/*` — `Elaboration` (synthesize/check dispatch), `Operators`, `PatternCheck`, `CaseSplit`, `Mutual`, `Unify` (incl. deferred instance resolution), `Declarations{,/Data,/Record,/Definition}`.
- `app/Main.hs` + `app/Repl/*` — CLI (`check`, `format`, `run` modes) and REPL; commands live in one table in `Repl.Commands` (drives dispatch, `:help`, completion).
- `test/Main.hs` + `Support`, `Generator`, `PropertyTests`, `SyntaxTests`, `EvaluationTests`, `InferenceTests`, `Regressions`.

## Conventions
- Commits: `feat|refactor|fix|chore|style: short description`, one per area.
- Explicit export and import lists, 4-space indentation, descriptive camelCase names.
