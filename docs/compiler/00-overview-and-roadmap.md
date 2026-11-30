# 00 — Architecture Overview & Incremental Roadmap

## 1. Executive Architecture

This document suite specifies an **Option 3 native compiler backend** for Ambiguos: a dependently typed erasure pass (`LIR`), an ANF/join-point intermediate representation (`LCNF`), a typed-erased middle-end optimiser, **Perceus reference counting** with **Functional But In-Place (FBIP)** `reset`/`reuse` mutation, and **textual LLVM 21 opaque-pointer (`ptr`) code generation** linked against a compact C99 runtime (`rts/amb_rts.c`).

The compiler attaches cleanly after Ambiguos's existing front-end (`Lexer` → `Layout` → `Parser` → `PatternMatch` → `TypeChecker`), reading the elaborated AST and `Context` (`contextValues`, `contextTypes`, `contextData`, `contextRecords`, `contextInstances`) without altering the interactive NbE evaluator or typechecker semantics.

```mermaid
flowchart TD
    SRC["Ambiguos Source (.amb)"] --> FE["Existing Front-End: Parse + PatternMatch + TypeChecker"]
    FE --> CTX["Elaborated AST & Context (contextValues / contextTypes / contextData)"]
    CTX --> P1["Pass 1: Sort & Proof Erasure (AST -> LIR)"]
    P1 --> L1["lintLIR + evalLIR Oracle"]
    P1 --> P2["Pass 2: ANF / Join-Point Lowering (LIR -> LCNF)"]
    P2 --> L2["lintLCNF + evalLCNF Oracle"]
    P2 --> P3["Pass 3: Middle-End Optimisations (Simplify, CaseOfCase, Specialize, Worker/Wrapper)"]
    P3 --> L2
    P3 --> P4["Pass 4: Closure Conversion + Fast/Slow Split + Perceus RC & Reset/Reuse"]
    P4 --> L3["lintRC + Heap Simulator"]
    P4 --> P5["Pass 5: Textual LLVM 21 (.ll) Emitter (Opaque ptr + fastcc + musttail)"]
    P5 --> VER["opt -passes=verify"]
    P5 --> CLANG["clang -O2 (.ll + rts/amb_rts.c) -> Native Binary"]
    CLANG --> DIFF["4-Way Differential Test Harness + ASan/UBSan + AMB_RTS_DEBUG=1"]
```

---

## 2. Why Textual LLVM 21 IR (`ptr`) + C99 RTS (`amb_rts.c`)

On this machine (`x86_64-unknown-linux-gnu`), `clang 21.1.8` and LLVM `21.1.8` (`opt`, `llc`, `clang`) are installed natively. Emitting **textual LLVM IR (`.ll`)** rather than binding to `llvm-hs` / LLVM C++ FFI gives five decisive engineering advantages:

| Criterion | Textual LLVM 21 (`.ll`) + C99 RTS | `llvm-hs` / C++ FFI | Hand-Rolled x86_64 Assembly |
| :--- | :--- | :--- | :--- |
| **GHC compatibility** | Zero C++ ABI / GHC 9.10 (`base ^>=4.20.2.0`) lock-in; pure `text` builder | Breaks across LLVM major versions; heavy C++ FFI build pain | High maintenance per ISA |
| **Opaque pointers** | LLVM 15+ uses a single `ptr` type; eliminates bitcast clutter and type-mismatch boilerplate | Often forces typed pointer workarounds | Untyped registers |
| **Testability** | `opt -passes=verify` validates SSA/dominance/intrinsics; golden `.ll` diffs are human-readable | Opaque in-memory bitcode | Hard to inspect optimization effects |
| **Portability & ABI** | C99 `rts/amb_rts.c` handles bigint/UTF-8/IO/debug allocator; `clang -O2` handles register allocation & instruction selection across x86_64/arm64 | Requires FFI shims anyway | Single architecture only |
| **Build caps** | Compiling `.ll` + `amb_rts.c` via `clang -O2` uses minimal RAM, fitting `AGENTS.md` limits (`7.5 GB` RAM, `-j1`) | Linking `libLLVM.so` spikes memory | Fast, but high engineering cost |

---

## 3. Target Module Layout

All compiler modules live under `src/Compiler/` (and runtime files under `rts/`), cleanly separated from the existing typechecker and NbE evaluator:

```text
src/Compiler/
├── Driver.hs            -- `ambiguos compile` pipeline, artifact emission, clang invocation
├── LIR.hs               -- Erased Lambda IR AST + pretty-printer
├── LIR/
│   ├── Erase.hs         -- Sort/proof erasure (`AST` + `Context` -> `LIR`)
│   ├── DesugarCase.hs   -- Nested patterns, guards, LitString, where-blocks -> flat Case
│   ├── Lint.hs          -- `lintLIR`: scoping, arity, no un-erased Universe/Pi/MetaVar
│   └── Eval.hs          -- `evalLIR`: definitional oracle matching NbE
├── LCNF.hs              -- ANF + Join-Point IR AST + pretty-printer
├── LCNF/
│   ├── Lower.hs         -- `LIR` -> `LCNF` (ANF, Join points, DataInfo constructor tags)
│   ├── Lint.hs          -- `lintLCNF`: ANF atomicity, tail-only `Jump` invariants
│   ├── Eval.hs          -- `evalLCNF`: reference interpreter + optional heap/RC simulator
│   ├── Simplify.hs      -- Shrinking inlining, beta/let-float, DCE, PrimOp const-folding
│   ├── CaseOfCase.hs    -- Outer `Case` pushdown via shared Join points
│   ├── Specialize.hs    -- Type-class dictionary & HKT monomorphization (fuel-bounded)
│   ├── WorkerWrapper.hs -- Scalar unboxing (`Int`/`Float`/`Char`/flat `Pair`/`Record`)
│   └── ClosureConvert.hs-- Lambda lifting, `@fn_fast`/`@fn_clos` split, tail loopification
├── Perceus.hs           -- Ownership analysis, borrow inference, `inc`/`dec`, `reset`/`reuse`
├── Perceus/
│   └── Lint.hs          -- `lintRC`: static linearity & ownership verification
├── Codegen/
│   └── LLVM.hs          -- Textual LLVM 21 `.ll` emitter (`ptr`, `fastcc`, `musttail`, DWARF/spans)
└── Interface.hs         -- Binary `.ambi` module interface serialization & incremental cache

rts/
├── amb_rts.h            -- Tagged value macros, `AmbObj` header, C99 RTS declarations
└── amb_rts.c            -- Allocator, Perceus RC/reuse, limb BigInt, UTF-8 String, IO, `AMB_RTS_DEBUG=1`
```

---

## 4. Incremental Session-by-Session Roadmap (`M0`–`M8`)

Each milestone is scoped to **~250–450 LOC**, fits comfortably inside a single development session, and ends with an automated test gate obeying `AGENTS.md` resource caps (`nice -n 19 cabal build ... -j1 --ghc-options=-j1`, `ulimit -v 2500000`, `timeout 120 ... +RTS -M1g -RTS`).

### M0 — Driver Skeleton, IR Scaffolds & Differential Harness
- **Goal**: Wire `ambiguos compile <file.amb> [-o out] [--emit-lir|--emit-lcnf|--emit-ll]` into `app/Main.hs` and scaffold the differential test runner in `test/`.
- **Modules**: `src/Compiler/Driver.hs`, `app/Main.hs` (CLI flag dispatch), `test/CompilerTests.hs`.
- **Estimated LOC**: ~250 LOC.
- **Prerequisites**: Existing front-end (`Module.loadModuleWithGoals`, `TypeChecker`).
- **Exit Deliverable**: Running `$(cabal list-bin ambiguos) compile prelude.amb --emit-ll` parses, typechecks, and invokes the stub pipeline cleanly; `ambiguos-test` invokes the compiler test group.
- **Automated Test Gate**: `cabal build all -j1 --ghc-options=-j1` passes with zero `-Wall` warnings; `ambiguos-test` passes all existing + M0 smoke tests under `+RTS -M1g -RTS`.

### M1 — Type, Universe & Proof Erasure (`AST` → `LIR`)
- **Goal**: Implement Letouzey/Brady sort-and-proof erasure (`AST` + `Context` → `LIR`), `CaseBranch` desugaring (nested patterns, `PatAs`, `PatLit`, `LitString`, `BoolGuard`, `PatGuard`, `branchWhere`), `IO` world-token thunking, `lintLIR`, and `evalLIR`.
- **Modules**: `src/Compiler/LIR.hs`, `src/Compiler/LIR/Erase.hs`, `src/Compiler/LIR/DesugarCase.hs`, `src/Compiler/LIR/Lint.hs`, `src/Compiler/LIR/Eval.hs`.
- **Estimated LOC**: ~420 LOC.
- **Prerequisites**: `M0`.
- **Exit Deliverable**: `prelude.amb`, `filter.amb`, and `test/Regressions.hs` definitions erase cleanly to `LIR` with zero `Universe`/`Pi`/`Id`/`Void` runtime remnants.
- **Automated Test Gate**: `lintLIR` passes on 100% of `prelude.amb` + regression fixtures; `evalLIR` matches `Evaluation.Eval` (`NbE`) across all `Regressions.hs` `Evaluates` probes and `PropertyTests.hs` generated terms.

### M2 — `LCNF` Lowering (ANF, Join Points, Explicit Tags)
- **Goal**: Lower `LIR` into `LCNF` with A-normalized atomic arguments, explicit constructor tags derived from `DataInfo`, join points for guard fallthrough and shared control flow, `lintLCNF`, and `evalLCNF`.
- **Modules**: `src/Compiler/LCNF.hs`, `src/Compiler/LCNF/Lower.hs`, `src/Compiler/LCNF/Lint.hs`, `src/Compiler/LCNF/Eval.hs`.
- **Estimated LOC**: ~380 LOC.
- **Prerequisites**: `M1`.
- **Exit Deliverable**: Every definition in `prelude.amb` lowers to valid ANF `LCNF` with verified join-point tail invariants.
- **Automated Test Gate**: `lintLCNF` passes on all lowered programs; 3-way equivalence (`NbE == evalLIR == evalLCNF`) passes across all regression probes and 200+ generated property cases.

### M3 — Closure Conversion, Fast/Slow Arity Split & Tail-Call Loopification
- **Goal**: Lambda-lift nested lambdas, compute free variables, emit dual entrypoints (`@fn_fast` direct arity-N + `@fn_clos` PAP-dispatching wrapper), and detect self-tail-recursion for LLVM loopification.
- **Modules**: `src/Compiler/LCNF/ClosureConvert.hs`, updates to `src/Compiler/LCNF.hs` & `src/Compiler/LCNF/Lint.hs`.
- **Estimated LOC**: ~320 LOC.
- **Prerequisites**: `M2`.
- **Exit Deliverable**: Top-level closed `LCNF` functions ready for flat C-like codegen; `evalLCNF` validates closure-converted IR.
- **Automated Test Gate**: `lintLCNF` (closedness check: zero free variables in nested lambdas, zero unlifted closures) + 3-way equivalence preserved after closure conversion.

### M4 — Baseline LLVM 21 Emitter & C99 Runtime (`rts/amb_rts.c`)
- **Goal**: Emit textual LLVM 21 `.ll` using opaque `ptr` types, implement `rts/amb_rts.h` + `rts/amb_rts.c` (tagged 63-bit fixnums, immediate scalars/nullary ctors, heap `AmbObj`, overflow limb `BigInt`, `AmbString` / `List Char` interop, all 54 `PrimOp`s from `src/AST.hs`), and compile/execute native binaries via `clang -O2`.
- **Modules**: `src/Compiler/Codegen/LLVM.hs`, `rts/amb_rts.h`, `rts/amb_rts.c`, `src/Compiler/Driver.hs` (link step).
- **Estimated LOC**: ~450 LOC (Haskell emitter ~280 LOC, C99 RTS ~170 LOC initially, expanded with BigInt/String helpers). *(Split into M4a: tagged values + integer/ADT/closure codegen and M4b: BigInt + Float + String + IO PrimOps if kept under 400 LOC per commit.)*
- **Prerequisites**: `M3`.
- **Exit Deliverable**: `ambiguos compile` produces working standalone ELF executables for `prelude.amb` tests, `filter.amb`, and `IO` programs (`putStrLn`, `getLine`, `readFile`, `writeFile`).
- **Automated Test Gate**: `opt -passes=verify` passes on every emitted `.ll`; 4-way differential suite (`NbE == evalLIR == evalLCNF == native binary`) + `Total` primitive probes pass under `ulimit -v 2500000`.

### M5 — Perceus Reference Counting, Borrow Inference & `reset`/`reuse` (FBIP)
- **Goal**: Insert precise `inc`/`dec` instructions via backward liveness, infer `@borrowed` parameters across SCCs, fuse dead-deallocation + allocation into `reset`/`reuse` (FBIP in-place mutation), and add `AMB_RTS_DEBUG=1` leak/UAF/reuse-audit checks.
- **Modules**: `src/Compiler/Perceus.hs`, `src/Compiler/Perceus/Lint.hs`, updates to `src/Compiler/Codegen/LLVM.hs`, `src/Compiler/LCNF/Eval.hs` (heap RC simulator), `rts/amb_rts.c`.
- **Estimated LOC**: ~420 LOC.
- **Prerequisites**: `M4`.
- **Exit Deliverable**: Zero-leak native executables with verified in-place reuse on `map`, `filter`, and tree updates.
- **Automated Test Gate**: `lintRC` passes; `AMB_RTS_DEBUG=1` asserts `live_objects == 0` at exit and passes under `clang -fsanitize=address,undefined` and `AMB_RTS_FORCE_SHARE=1` fuzzing.

### M6 — Middle-End Optimisations Part 1 (Simplifier, Case-of-Case, Constructor Specialization)
- **Goal**: Implement shrinking/small-function inlining (with mutual-SCC loop-breaker flags), dead-code & dead-argument elimination, let-floating, `PrimOp` constant folding, `CaseOfCase` via join points, and known-constructor folding.
- **Modules**: `src/Compiler/LCNF/Simplify.hs`, `src/Compiler/LCNF/CaseOfCase.hs`.
- **Estimated LOC**: ~380 LOC.
- **Prerequisites**: `M3` (and integrates cleanly before `M5` Perceus pass).
- **Exit Deliverable**: Verified optimisation pipeline shrinking `LCNF` size and eliminating intermediate allocations.
- **Automated Test Gate**: `lintLCNF` after every fixpoint iteration + 4-way differential equivalence (`unopt == opt == native`) + optimization assertion probes (`CaseOfCase` eliminates intermediate `Maybe`/`Either` box).

### M7 — Middle-End Optimisations Part 2 (Dictionary Specialization, Worker/Wrapper Unboxing, Closed `Nat`)
- **Goal**: Monomorphize type-class dictionary and HKT (`Functor`/`Monad`) functions under a specialization fuel bound, split scalar-heavy functions into unboxed `$wfn` workers (`i64`, `double`, `i32` `Char`, unboxed return pairs), and optimize closed `Nat` arithmetic/recursion where provably bounded or using `natToInt` fusion.
- **Modules**: `src/Compiler/LCNF/Specialize.hs`, `src/Compiler/LCNF/WorkerWrapper.hs`.
- **Estimated LOC**: ~400 LOC.
- **Prerequisites**: `M6`.
- **Exit Deliverable**: Zero-overhead type-class dispatch (`==`, `+`, `<`, `fmap`, `>>=`) on concrete types and unboxed numeric loops.
- **Automated Test Gate**: `.ll` inspection probes assert 0 indirect dictionary calls in specialized `bothEq`/`listEq`/`sum`, unboxed `i64`/`double` signatures in `$w` workers, and 4-way equivalence on all polymorphic/HKT tests.

### M8 — Large-Program Compiler Scaling (`.ambi` Interfaces, Incremental Graph & Typechecker Indexing)
- **Goal**: Binary `.ambi` module interfaces (serialized `Context` + `LCNF` unfoldings), content-hashed incremental compilation, discrimination-tree + tabled typeclass resolution in `TypeChecker/Unify.hs`, `IntMap` metavariables, and CoW `Array a` / flat `Text` primitives.
- **Modules**: `src/Compiler/Interface.hs`, updates to `src/Module.hs`, `src/TypeChecker/Types.hs`, `src/TypeChecker/Meta.hs`, `src/TypeChecker/Unify.hs`, `rts/amb_rts.c`.
- **Estimated LOC**: ~450 LOC (split across `.ambi` interface serialization and typechecker indexing).
- **Prerequisites**: `M7`.
- **Exit Deliverable**: `prelude.amb` loads from cached `prelude.ambi` in `< 5 ms`; multi-module 50k+ LOC stress benchmarks typecheck and compile incrementally without quadratic slowdowns.
- **Automated Test Gate**: Cold vs warm `.ambi` build equivalence tests, incremental rebuild minimal-recompilation test, typeclass scaling benchmark (`N = 500` instances), and full regression + sanitizer pass.

---

## 5. Summary Table

| Milestone | Key Modules | Est. LOC | Primary Test Gate |
| :--- | :--- | :---: | :--- |
| **M0** | `Driver.hs`, `Main.hs`, `CompilerTests.hs` | ~250 | `-Wall` clean build + CLI smoke test |
| **M1** | `LIR.hs`, `Erase.hs`, `DesugarCase.hs`, `LIR/{Lint,Eval}.hs` | ~420 | `lintLIR` + `NbE == evalLIR` on regressions & props |
| **M2** | `LCNF.hs`, `Lower.hs`, `LCNF/{Lint,Eval}.hs` | ~380 | `lintLCNF` + `NbE == evalLIR == evalLCNF` |
| **M3** | `ClosureConvert.hs` | ~320 | Closedness `lintLCNF` + 3-way equivalence |
| **M4** | `Codegen/LLVM.hs`, `rts/amb_rts.{h,c}` | ~450 | `opt -passes=verify` + 4-way native diff + 54 `PrimOp`s |
| **M5** | `Perceus.hs`, `Perceus/Lint.hs`, RTS debug | ~420 | `lintRC` + `AMB_RTS_DEBUG=1` + ASan/UBSan + forced-share fuzz |
| **M6** | `Simplify.hs`, `CaseOfCase.hs` | ~380 | `unopt == opt` + Case-of-Case / DCE probes |
| **M7** | `Specialize.hs`, `WorkerWrapper.hs` | ~400 | 0 dict calls in `.ll` + unboxed worker probes |
| **M8** | `Interface.hs`, `Unify.hs`, `Meta.hs`, `Module.hs` | ~450 | `.ambi` cache equivalence + 500-instance scaling gate |

---

## 6. Ambiguos-Specific Risk Register

| Risk | Root Cause in Codebase | Mitigation Across Documents |
| :--- | :--- | :--- |
| **Erasing runtime-relevant implicits or `Instance` dicts** | `Visibility` mixes erasable `{a :: Type}` with computational `{n :: Nat}` and `{{Eq a}}` (`AST.hs`, `Elaboration.hs`) | Classify solely by **reduced type sort** (`01-erasure-and-lir.md`), keeping all `Instance` dicts and computational implicits while erasing `Universe`, `Id`, and `Void` terms regardless of visibility. |
| **Premature `IO` execution inside pure data** | `Evaluation/Eval.hs` builds suspended `VPrimOp IOPutStrLn ...` nodes; `[putStrLn "a"]` must NOT print until bound into `main` | Lower `IO a` to a 1-arg thunk `RealWorld# -> a` (`01-erasure-and-lir.md`), where `RealWorld#` is `□`, and mark `IO` primops effectful in `LCNF` (`02-lcnf-and-optimisations.md`). |
| **`String` vs `List Char` runtime mismatch** | `prelude.amb` defines `type String = [Char]`; `Eval.hs` `fuseListConstructor` and `tryMatch` allow `Case` on `"abc"` via `[]`/`(:)` | Give `AmbString` (`kind = STRING`) the exact `List` tag (`tag = 0` for `""`, `tag = 1` for non-empty), and handle `AMB_KIND_STRING` in `List` head/tail projection (`03-memory-perceus-and-rts.md`). |
| **Elaborated `Case` still holds complex patterns & guards** | `PatternCheck.hs` keeps `PatAs`, `PatLit`, `PatTuple`, `PatList`, `BoolGuard`, `PatGuard`, and `branchWhere` in `CaseBranch` | Dedicated `DesugarCase.hs` in **M1** compiles nested `CaseBranch` matrices into flat single-tag `Case` + `Join` fallthroughs (`01-erasure-and-lir.md`). |
| **LLVM `sdiv`/`srem` semantic divergence & `Total` traps** | `Evaluation/Primitive.hs` uses Haskell floored `div`/`mod` and stuck `VPrimOp` for `div/0`, `pow < 0`, out-of-range `IntToChar` | Emit floored div/mod helper (`03-memory-perceus-and-rts.md`) and shared total boundary semantics across `evalLIR`, `evalLCNF`, and `amb_rts.c` (`01-erasure-and-lir.md`). |
| **63-bit fixnum overflow vs arbitrary-precision `LitInt :: Integer`** | `AST.Literal` uses unbounded `Integer` (`AST.hs:56`) | Tagged 63-bit fixnums on fast path with `llvm.sadd/ssub/smul.with.overflow.i63` spilling seamlessly to `AMB_KIND_BIGINT` (`03-memory-perceus-and-rts.md`). |
| **Polymorphic recursion blowing up dictionary specialization** | `Specialize.hs` instantiating recursive calls with growing type args (`Box (Box a)`) | Enforce specialization depth/fuel limit + `(fn, head-shape)` memoization cache (`02-lcnf-and-optimisations.md`). |
| **Perceus double-dec on static literals or `reset`/`reuse` aliasing** | Static `.rodata` strings/nullary terms and shared closures passed into `reset` | Immortal `rc = UINT32_MAX` sentinel skipped by `inc`/`dec`/`reset`; `AMB_RTS_DEBUG=1` + forced-share fuzzing (`03-memory-perceus-and-rts.md`, `05-testing-and-verification-strategy.md`). |
