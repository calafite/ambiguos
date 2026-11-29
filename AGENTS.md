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
