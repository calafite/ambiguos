# Building and testing

Run everything from the repository root, because the tests load `.amb` files from it.

## Requirements

- GHC 9.10 or newer and cabal-install 3.4 or newer. CI uses GHC 9.10.3 and
  cabal-install 3.14.1.1.
- `clang` and LLVM's `opt`. The LLVM tests fail without them. CI uses LLVM 21.

## Build

```sh
nice -n 19 cabal build all -j1 --ghc-options=-j1
nice -n 19 cabal build ambiguos-test -j1 --ghc-options=-j1
```

The build must be free of warnings; CI adds `-Werror`. The `nice` and `-j1` settings
keep the build light on a small machine and are optional.

## Run the tests

```sh
T=$(cabal list-bin ambiguos-test)
bash -c "ulimit -v 2500000; timeout 600 $T +RTS -M1g -RTS"
```

Keep the memory and time limits: an evaluator that loops can use up all memory in
seconds. CI uses the same limits. The suite is a plain program that exits with a
failure status if any check fails.

## What the tests cover

All files are in `test/`. Names beginning with `Core` test the Core alone or through
the gate, and the matching file without the prefix tests the elaborator.

| Area | Files |
| :--- | :--- |
| Lexer, layout, parser, formatter, completion | `SyntaxTests` |
| Evaluation and definitional equality | `EvaluationTests`, `EtaTests`, `StuckMatchTests`, `BranchOrderTests`, `BoundedArithmeticTests`, `GuardedUnfoldingTests` |
| Inference, holes and case splitting | `InferenceTests`, `UnsolvedImplicitTests`, `MetavariableScopeTests` |
| Language regressions, as a table of accepted and refused programs | `Regressions` |
| Modules and the prelude | `ModuleMergeTests`, `PreludeTrustTests`, `BuiltinDataTests` |
| Binding and substitution | `AlphaEquivalenceTests`, `Binder*Tests`, `BindingIdentityTests`, `LocalDefinitionTests`, `CoreTermTests` |
| `Prop`, identity and irrelevance | `PropGuardTests`, `IdentityTests`, `IrrelevanceTests`, `InjectivityTests`, `ProofConversionTests`, and the `Core*` files |
| Quotients and `propext` | `QuotientTests`, `PropextTests`, and the `Core*` files |
| Termination and accessibility | `TerminationTests`, `FunctionFieldTests`, `WellFoundedTests`, `MeasureFixTests`, `AccessFixTests`, and the `Core*` files |
| Datatype declarations | `DatatypeGroupTests`, `DeclarationOrderTests`, `SharedNameTests`, `CoreDataTests` |
| The gate, its lowering and its budget | `CoreGateTests`, `CoreLowerTests`, `CoreBudgetTests`, `CoreExplainTests` |
| Matches and primitives in the Core | `Core*CaseTests`, `CoreTextTests`, `CoreIndexEquationTests`, `CorePrimitiveTests`, `CoreConversionOperationTests` |
| `byRun`, `run` and proof erasure | `RunFactTests`, `RunProofTests`, `RunCastTests`, `SharedGlobalTests`, `ProofErasureTests` |
| Literals, characters and operators | `FloatLiteralTests`, `CharacterTests`, `TextIndexTests`, `OperatorMeaningTests`, `PrimitiveQuoteTests`, `ClauseMeaningTests` |
| Agreement between the kernel, the Core and a run | `ReaderAgreementTests` |
| Known soundness attacks, each refused for its stated reason | `ExploitTests`, over `paper/benchmarks/exploit_*.amb` |
| Random testing: 22 properties, 6,400 cases | `PropertyTests` |
| Native compiler and runtime | `Compiler*Tests`, `RuntimeTests` |

Programs used as input are in `test/fixtures/`. A new regression usually belongs in the
table in `Regressions.hs`, which reports every failing entry before it exits.

## Compiler and runtime tests

The compiler tests check each intermediate representation with its linter, compare the
results of the interpreters for the intermediate stages with native code, and verify
the emitted IR with `opt`. C harnesses (`test/*_harness.c` and
`test/runtime_abi_test.c`) link against the runtime to test its ABI, reference
counts, constructor reuse and behaviour under sanitizers. Some tests run again with
`AMB_RTS_FORCE_SHARE=1`, which disables constructor reuse, to check that the results
do not change.

## Benchmarks

`paper/benchmarks/run_benchmarks.sh` runs the measurements and soundness probes used in
the papers. The recorded results are in
[`paper/benchmarks/results.md`](../paper/benchmarks/results.md).
