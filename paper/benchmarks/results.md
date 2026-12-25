# Paper Benchmark and Probe Results

All runs were executed from the repository root using [run_benchmarks.sh](file:///home/walt/.repos/ambiguos/paper/benchmarks/run_benchmarks.sh) against the built `ambiguos` binary (`+RTS -M1g -RTS`) on `Linux 6.18.67_1 x86_64`.

## 1. Soundness Exploit Probes

Every exploit probe was rejected by `ambiguos check` with exit code `1`.

| Probe | Target hole | Observed outcome |
| --- | --- | --- |
| [exploit_hole1_partial_void.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_hole1_partial_void.amb) | Partial uninhabited type (`Void`) | Rejected (exit 1): `Partial definition 'bad' requires a total witness of inhabitation for its return type: Void` |
| [exploit_hole2_positivity.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_hole2_positivity.amb) | Non-strictly positive data (`Refutation Bad`) | Rejected (exit 1): `Non-strictly positive occurrence of 'Bad' in constructor 'Bad'` |
| [exploit_hole3_fake_ctor.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_hole3_fake_ctor.amb) | Constructor returning foreign type (`MkFake :: Void`) | Rejected (exit 1): `Constructor 'MkFake' of data type 'Fake' must return an application of 'Fake', but returns: Void` |
| [exploit_hole4_occurs.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_hole4_occurs.amb) | Unification occurs-check bypass (`v = Just (getNat v)`) | Rejected (exit 1): `Non-exhaustive pattern match on data type 'Id'. Missing constructor(s): Refl` |
| [exploit_hole6_type_in_type.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_hole6_type_in_type.amb) | Universe cumulativity / `Type : Type` (`cast`) | Rejected (exit 1): `Type mismatch: Expected: Type 1 -> Type  |  Actual: Type -> Type` |
| [exploit_open_byrun.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_open_byrun.amb) | Open `byRun` under binder `n :: Nat` | Rejected (exit 1): `byRun expression is not closed (free locals: n): hasAtLeast n (nonstandard Unit)` |
| [exploit_unstratified_byrun.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_unstratified_byrun.amb) | Self-referential `byRun` inside `partial selfRun` | Rejected (exit 1): `byRun expression is unstratified: depends on active definition(s) selfRun: selfRun` |

## 2. Core Kernel Verification and Trust Footprint

Both standalone benchmarks passed independent Core kernel checking (`ambiguos check --core --trust`) with exit code `0`:

1. [lazynat_core.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/lazynat_core.amb):
   - Status: `✓ paper/benchmarks/lazynat_core.amb (core verified)`
   - Partial constants (1): `nonstandard`
   - `byRun` facts (1): `_byRun_0 (steps = 28, k >= 29): hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit)`
2. [bench_collatz_byrun.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/bench_collatz_byrun.amb):
   - Status: `✓ paper/benchmarks/bench_collatz_byrun.amb (core verified)`
   - Partial constants (1): `collatzHitsOne`
   - `byRun` facts (1): `_byRun_0 (steps = 1643, k >= 1644): collatzHitsOne 27`

`bench_collatz_byrun.amb` proves `Id Bool (collatzHitsOne 27) True` via strict evaluation of a `partial` definition (`111` Collatz steps from `27` to `1`, taking `1643` strict evaluation steps and requiring `k >= 1644` unfoldings), which the type kernel cannot unfold with `Refl` because `collatzHitsOne` is `partial` and opaque.

## 3. Total Primality Check Timing (`n = 25013`)

Comparing [bench_prime_kernel.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/bench_prime_kernel.amb) (`Refl Bool True` evaluated by NbE conversion in the surface typechecker) against [bench_prime_byrun.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/bench_prime_byrun.amb) (`byRun (isPrimeInt 25013)` evaluated by the strict evaluator) over 3 runs each:

| Benchmark | Run 1 (ms) | Run 2 (ms) | Run 3 (ms) | Median (ms) | Mean (ms) | Recorded steps / bound |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `bench_prime_kernel` (`Refl`) | 1518.37 | 1525.09 | 1536.50 | 1525.09 | 1526.66 | N/A (NbE conversion) |
| `bench_prime_byrun` (`byRun`) | 72.37 | 74.70 | 67.82 | 72.37 | 71.63 | `steps = 225109`, `k >= 225110` |

These times are from before the Core ran on every module. The first program now needs `--core-steps 1000000`, because the Core refuses a check that uses up its usual step budget.

Observed speedup: `21.07x` (median) and `21.31x` (mean), with zero partial constants in the trust footprint (`partial constants: (none)`).

## 4. Native Compilation and Reuse/Sharing Differential Check

[lazynat_native.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/lazynat_native.amb) compiled cleanly to a native executable (`5 definitions`) via `ambiguos compile` and produced identical stdout (`ok`) with `AMB_RTS_FORCE_SHARE` unset (in-place constructor reuse enabled) and `AMB_RTS_FORCE_SHARE=1` (in-place constructor reuse disabled, forcing fresh allocations).
