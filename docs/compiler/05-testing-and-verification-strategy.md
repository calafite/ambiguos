# 05 — Multi-Tier Testability, Sanitizers & Performance Gates

## 1. Philosophy: Correctness & Memory Safety at Every Pass

Compiler bugs compound silently when passes are tested only end-to-end. This backend embeds **five orthogonal verification layers**, ensuring every milestone (`M0`–`M8`) is mechanically verified before moving to the next, while respecting `AGENTS.md` resource caps (`nice -n 19 cabal build ... -j1 --ghc-options=-j1`, `ulimit -v 2500000`, `timeout 120 ... +RTS -M1g -RTS`).

```mermaid
flowchart TD
    L1["Layer 1: Pass-to-Pass IR Linters (lintLIR, lintLCNF, lintRC)"] --> L2["Layer 2: 4-Way Differential Oracle (NbE == evalLIR == evalLCNF == Native Binary)"]
    L2 --> L3["Layer 3: Perceus Heap Simulator + AMB_RTS_DEBUG=1 + Forced-Share Fuzzing"]
    L3 --> L4["Layer 4: LLVM opt -passes=verify + clang ASan/UBSan"]
    L4 --> L5["Layer 5: Optimization Assertion Probes (0 dict calls, reuse hits, O(1) stack)"]
```

---

## 2. Layer 1 — Pass-to-Pass Structural IR Linters

Run automatically inside `ambiguos-test` (and via `--verify-ir` flag in `ambiguos compile`) after **every** transformation pass:

| Linter | Module | Checks Enforced |
| :--- | :--- | :--- |
| **`lintLIR`** | `src/Compiler/LIR/Lint.hs` (M1) | Closed `LVar` scoping; valid `LGlobal` refs; saturated `LCon`/`LPrim` arities; flat single-level `LCase` branches; zero leaked `MetaVar`/`Hole`/`Universe`/`Pi`/`Identity`/`J`/`IOPure`/`IOBind`. |
| **`lintLCNF`** | `src/Compiler/LCNF/Lint.hs` (M2, M3, M6, M7) | Unique SSA `VarId`/`JoinId`; strict ANF atomicity (`Arg` only in calls/ctors/jumps); **join-point tail-only invariant** (`CJump` never inside `LetVal` or crossing `LValClosure`); `Rep` consistency (`RI64`/`RF64`/`RChar`/`RBoxed`); post-M3 zero `LValClosure` nodes; effectful `LPrimIO` preservation. |
| **`lintRC`** | `src/Compiler/Perceus/Lint.hs` (M5) | Every owned parameter/local is consumed or `dec`-ed along **every** control-flow path exactly once (linear ownership accounting); borrowed variables are never `dec`-ed or `reset`; `reuse` always paired with dominating `reset` of compatible size; `inc` never emitted on `RErased` or unboxed scalars. |

Any linter violation immediately aborts with the offending `FunDecl` pretty-printed and the exact pass name (`"lintLCNF failed after CaseOfCase in @listEq"`).

---

## 3. Layer 2 — 4-Way Differential Property & Regression Testing

### 3.1 Reusing & Extending `test/Regressions.hs` and `test/PropertyTests.hs`
We extend `test/CompilerTests.hs` to run **all** existing semantic probes in `test/Regressions.hs` (`patterns`, `expressions`, `aliases and records`, `classes`, `mutual recursion`, `indexed families`, `filter.amb`) plus new property generators in `test/PropertyTests.hs` through **four independent evaluators**:

$$\text{NbE } (\texttt{Evaluation.Eval}) \equiv \texttt{evalLIR} \equiv \texttt{evalLCNF}_{\text{unopt}} \equiv \texttt{evalLCNF}_{\text{opt}} \equiv \text{Native Binary } (\texttt{clang -O2})$$

### 3.2 Canonical Result Serialization for Differential Comparison
Because native binaries print via `IO` / stdout rather than returning Haskell `Evaluation.Value`, the test harness appends a tiny canonical printer wrapper in test mode (`showResult :: T -> String` for `Int`, `Float`, `Char`, `Bool`, `Ordering`, `Nat`, `List`, `Maybe`, `Either`, `Pair`, `Unit`, `String`) and compares:
- **Pure expression probes** (`Evaluates` in `Regressions.hs`): exact structural equality of canonical serialized output across NbE, `evalLIR`, `evalLCNF`, and native stdout.
- **`Total` probes** (`primIntDiv 7 0`, `primIntMod 7 0`, `primIntPow 2 (0 - 1)`, `primIntToChar 1114112`, `primIntToChar (0 - 1)` in `Regressions.hs:179-183`): assert zero crash/trap/abort and total termination in native binary.
- **`IO` trace probes**: programs using `putStr`, `putStrLn`, `getLine`, `readFile`, `writeFile`, and **suspended `IO` values inside lists/lets** (`let unused = putStrLn "bad" in putStrLn "good"`, `[putStrLn "a", putStrLn "b"]`) compare exact captured `stdin` → `(stdout, file writes)` transcripts between `Evaluation.executeIO` and the native executable!

### 3.3 Extended Well-Typed Property Generators
Extend `test/Generator.hs` + `test/PropertyTests.hs` with deterministic seeded generators (`Property { propertySeed, propertyCases, propertySize }`) covering:
1. **Integer/BigInt edge cases**: boundary values around `2^62 - 1`, `-2^62`, `2^63`, floored `div`/`mod` with negative dividends/divisors, `IntFold`, overflow chains.
2. **Higher-order closures & PAPs**: curried 3–5 arg functions partially applied inside `List`s and returned from `Case` branches.
3. **Nested ADTs, GADTs & Proofs**: `Vec`, `Fin`, `Id` (`sym`/`trans`/`cong`/`subst`/`reflVal`), `Tree`/`Forest` mutual recursion, `Pair`/`Record` projections.
4. **Typeclasses & HKT**: `Eq`, `Ord`, `Functor`, `Monad` (`do`-blocks over `Maybe`, `List`, `IO`).

---

## 4. Layer 3 — Deterministic Perceus Memory & Reuse Auditing

Perceus bugs (double-free, leaks on early return, use-after-free on `reset`/`reuse`) can hide behind lucky allocator reuse unless attacked systematically:

1. **`evalLCNF` Abstract Heap Simulator (Haskell, M5)**:
   - Runs `LCNF` + Perceus `inc`/`dec`/`reset`/`reuse` against an explicit `IntMap HeapSlot` tracking `{ rc :: Int, freed :: Bool, tag :: Int, fields :: [SimVal] }`.
   - Fails immediately on: (a) dereferencing a freed slot, (b) `dec` when `rc <= 0`, (c) `reset` on `rc <= 0`, or (d) `liveSlots /= 0` upon program exit!
2. **C99 Runtime Debug Mode (`AMB_RTS_DEBUG=1`, M5)**:
   - Maintains global atomic/thread-local counters `live_objects`, `total_allocs`, `total_frees`, `reuse_hits`, `reuse_misses`.
   - `amb_free_slow` overwrites freed payloads with `0xDEADBEEFDEADBEEF` before `free()`.
   - `amb_run_main` asserts `live_objects == 0` before returning `0` from `main` (failing with non-zero exit code + object dump on any leak!).
3. **Forced-Sharing Dual-Path Fuzzing (`AMB_RTS_FORCE_SHARE=1`)**:
   - Every `reset`/`reuse` pair has two runtime branches: **unique (`rc == 1` in-place reuse)** and **shared (`rc > 1` dec + fresh alloc)**.
   - Running the entire differential test suite *twice* — once normally (`rc == 1` reuse active) and once with `AMB_RTS_FORCE_SHARE=1` (forcing every `amb_reset` to return `0` and fall back to `amb_dec` + `amb_alloc_con`) — guarantees **100% branch coverage** of both FBIP paths on every single test case!

---

## 5. Layer 4 — LLVM & C Sanitizers + Resource-Capped CI

Every `.ll` emitted in test/CI runs is checked through:
1. **LLVM IR Verifier**: `opt -passes=verify -disable-output <file>.ll` (catches malformed SSA, dominance violations, mismatched `musttail` signatures, or invalid intrinsics before `clang` codegen).
2. **ASan + UBSan Native Gate**:
   ```bash
   clang -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
     -DAMB_DEBUG out.ll rts/amb_rts.c -lm -o out_san
   AMB_RTS_DEBUG=1 timeout 30 ./out_san
   ```
   Catches out-of-bounds field projections, unaligned reads, signed integer UB in C RTS helpers, stack overflows, and heap leaks.
3. **Compliance with `AGENTS.md` Build & Execution Caps**:
   ```bash
   nice -n 19 cabal build all -j1 --ghc-options=-j1
   nice -n 19 cabal build ambiguos-test -j1 --ghc-options=-j1
   T=$(cabal list-bin ambiguos-test)
   bash -c "ulimit -v 2500000; timeout 120 $T +RTS -M1g -RTS"
   ```
   All compiler test suites keep generated `.ll`/binary artifacts in a bounded temporary scratch directory and clean up per case so RAM and disk stay well inside the `2.5 GB` virtual memory / `1 GB` GHC heap caps.

---

## 6. Layer 5 — Optimization Assertion Probes

In addition to semantic equivalence, regression tests in `test/CompilerTests.hs` assert **structural and performance invariants** so optimizations cannot silently regress:

| Probe | Target Program | Assertion Checked |
| :--- | :--- | :--- |
| **Zero-Dict Specialization (M7)** | `bothEq :: Eq a => Ord a => a -> a -> Bool` called at `Int` / `List Int` | Generated `.ll` for specialized `@amb_main` contains **0** indirect closure calls (`amb_apply`) and **0** `Eq`/`Ord` dictionary allocations. |
| **Proof & `J` Erasure (M1/M6)** | `sym`, `trans`, `transport` (`prelude.amb:380-394`) | `transport p prf x` lowers to identity (`ret i64 %x`); `Id`/`Refl` allocate 0 heap objects. |
| **Case-of-Case Elimination (M6)** | `ordLt (boolCompare x y)` and `case head xs of { Nothing -> ...; Just y -> ... }` | Specialized `.ll` contains **0** `amb_alloc_con` calls for intermediate `Ordering` or `Maybe`. |
| **FBIP In-Place Reuse (M5)** | `map (+ 1) xs` on unique `List Int` of length $N = 1000$ | Under `AMB_RTS_DEBUG=1`: `reuse_hits == 1000` and `total_allocs` after list construction is **0**! |
| **Zero-Leak Guarantee (M5)** | Full `Regressions.hs` + `filter.amb` + tree/closure stress tests | Under `AMB_RTS_DEBUG=1`: `live_objects == 0` at exit across all tests. |
| **Tail-Call Constant Stack (M3)** | `foldl (+) 0` over $N = 10^6$ elements, mutual `isEvenNat`/`isOddNat` for $N = 10^6$ | Executes to completion under `ulimit -s 1024` (1 MB stack cap!) in $O(1)$ stack space. |
| **Unboxing Probe (M7)** | Float numerical loop (`FloatAdd`/`FloatMul`/`FloatSqrt`) | Worker `@amb_$w...` signature uses LLVM `double` registers with **0** `AMB_KIND_FLOAT` heap allocations inside the loop. |
| **Interface Cache Probe (M8)** | Warm `ambiguos compile` importing `prelude.ambi` | Warm load skips `prelude.amb` parse/elab and completes typechecking in `< 10 ms`. |
