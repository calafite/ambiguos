# 06 — Execution Plan to a Production-Grade Compiled Language

## 1. Definition of Done

Ambiguos is a full compiled language when a user can:

1. build a multi-module package from source to a standalone native executable;
2. rely on the independent Core checker to reject invalid elaborator output;
3. use algebraic data types, dependent indices, type classes, records, higher-order
   functions, recursion, strings, files, and interactive IO in compiled code;
4. obtain deterministic diagnostics, artifacts, interfaces, and incremental builds;
5. link safe C FFI declarations and distribute packages reproducibly;
6. debug failures through source locations rather than generated IR;
7. trust differential, sanitizer, memory, and kernel-validation gates at every stage.

Passing a toy arithmetic program is not sufficient. The release gate is the checked
prelude, regression corpus, representative IO applications, and multi-module stress
programs running through the same public compiler command.

## 2. Non-Negotiable Invariants

- The surface elaborator, eraser, optimizer, and code generator are untrusted.
- Elaborated declarations must pass the independent Core checker before native code
  is emitted once Core coverage is complete.
- Every IR transition has a structural linter and a reference evaluator where
  practical.
- Compiler stages never emit artifacts after parse, type, goal, erasure, lint, or
  lowering failure.
- Runtime representation decisions are explicit metadata, not inferred again in
  LLVM emission.
- Effectful operations remain ordered and cannot be removed as dead pure code.
- Every merge is warning-free and runs under the repository memory and timeout caps.
- Features land as small commits and focused PRs with executable exit gates.

## 3. Delivery Sequence

### P0 — Frontend Correctness Baseline — Complete

The module driver, strict unsolved-goal behavior, independent Core foundation,
compiler driver, executable LIR, case lowering, primitive lowering, indexed-family
runtime relevance, and NbE/LIR differential tests are present.

Remaining foundation work is tracked in P7 rather than blocking the native backend:
full Core data/case checking, positivity, and termination certificates.

### P1 — Erased Runtime IR (`LIR`) — Complete with Explicit Limits

Exit evidence:

- the checked prelude erases to 270 runtime declarations;
- `lintLIR` passes;
- generated and regression NbE/LIR comparisons pass;
- flat explicit dependent motives distinguish runtime and erased branches.

Open limits:

- nested/guarded dependent motives and dependent `Refl` motives are rejected;
- constructor metadata does not yet retain datatype grouping for enum classification.

### P2 — ANF and Join-Point IR (`LCNF`) — Complete

Exit evidence:

- all 270 prelude declarations lower to ANF LCNF;
- every lowered module passes `lintLCNF`;
- cases share continuations through join points;
- 26 closed ground probes agree between LIR and LCNF;
- `ambiguos compile --emit-lcnf` writes deterministic textual output.

### P3 — Closure Conversion and Calling Conventions — Complete

Deliver in this order:

1. exact free-variable analysis and non-recursive lambda lifting;
2. recursive SCC lambda lifting for `CLetRec`;
3. post-conversion closedness mode in `lintLCNF`;
4. rewrite known saturated calls to `LValDirect`;
5. retain `LValPap` only for genuine partial applications and captured closures;
6. introduce fast entry metadata and the generic slow apply path;
7. loopify self-tail calls and preserve mutual tail calls explicitly;
8. run the three-way differential suite before and after conversion.

Exit gate:

- zero `LValClosure` nodes remain;
- every lifted function is closed except for globals;
- the complete prelude and regression corpus evaluate identically before and after
  closure conversion;
- call arities and PAP missing-arity metadata lint exactly.

Exit evidence:

- all 159 local prelude closures are lifted into 429 closed declarations;
- recursive closure groups use deterministic captures and contain no residual
  `LValClosure` nodes;
- call preparation emits direct calls, proper PAPs, tail calls, and loopified
  self recursion while preserving the 26-probe differential corpus;
- LLVM emits fast entries and generic slow entries with explicit ownership
  conventions.

### P4 — Baseline Native Backend — Complete

Split into reviewable slices:

1. define the 64-bit `AmbVal` tagged representation and constructor/PAP layouts;
2. add `rts/amb_rts.h` and `rts/amb_rts.c` with allocation, apply, primitive, string,
   BigInt, and IO entry points;
3. emit deterministic LLVM 21 opaque-pointer IR for declarations and control flow;
4. lower constructors, cases, joins, direct calls, closures/PAPs, and all primitives;
5. emit a native `main` wrapper that executes the suspended world-token closure;
6. invoke `clang` through an argument-vector process API, never a shell command;
7. support `--emit-ll`, `-c`, executable output, and explicit toolchain diagnostics.

Exit gate:

- `opt -passes=verify` accepts every generated module;
- standalone arithmetic, ADT, higher-order, recursive, string, BigInt, Float, and IO
  programs run;
- NbE, LIR, LCNF, and native results agree on the differential corpus;
- all total primitive edge cases match documented semantics.

Exit evidence:

- LLVM 21 IR covers integers within the fixnum range, constructors, cases, joins,
  PAPs, higher-order application, floats, UTF-8 strings, and IO;
- `ambiguos compile` links a standalone executable by default through `clang -O2`
  and the packaged C99 runtime;
- `opt -passes=verify`, native differential programs, exact stdin/stdout programs,
  and runtime sanitizer fixtures run in CI;
- native `main :: IO a` executes through `amb_run_main` and rejects invalid entry
  points before linking.

Additional evidence:

- arbitrary-precision signed integers use canonical base-2^32 limbs and
  normalize back to fixnums whenever possible;
- native literals, mixed-representation arithmetic, floor division/modulo,
  arbitrary-width exponentiation, formatting, comparisons, and IEEE-double
  conversions pass exact multi-limb oracle tests;
- public native programs execute values beyond 63 bits without wrapping and
  release all temporary big integers.

### P5 — Ownership and Memory Safety — In Progress

Implement Perceus after baseline code generation so ownership bugs are isolated from
calling-convention bugs:

1. backward liveness and ownership environments;
2. interprocedural borrowed-parameter fixpoint;
3. `inc`/`dec` insertion and `lintRC`;
4. immortal literals and nullary constructors;
5. `reset`/`reuse` and constructor-shape validation;
6. debug runtime counters, forced sharing, and deterministic heap simulation.

Exit gate:

- `AMB_RTS_DEBUG=1` reports zero live objects;
- ASan and UBSan pass;
- forced-share tests cannot trigger reuse aliasing;
- `map`, `filter`, and tree updates demonstrate verified reuse.

Implemented:

- whole-module borrowed-parameter inference with owned join and tail-call
  conventions;
- explicit LCNF `inc`/`dec`, last-use moves, allocating-literal materialization,
  and generated LLVM reference counting;
- an independent `lintRC` abstract verifier for borrows, moves, leaks,
  use-after-consume, joins, and non-boxed values;
- owned constructor projections and consuming generic-application ABI;
- runtime `reset`/`reuse` tokens, capacity and uniqueness checks, forced sharing,
  hit/miss counters, and debug poisoning;
- local straight-line constructor reuse: native `mapInc` records four in-place
  hits on a four-cell list, while forced sharing records zero hits and the same
  observable result;
- a deterministic pure Haskell heap simulator that first runs `lintRC`, models
  owned and borrowed entry arguments, projection retains, recursive release,
  direct calls and joins, and the exact constructor `reset`/`reuse` contract;
- the simulator also models partial applications: allocation with moved
  captures, extension that retains every old capture, saturation with the
  runtime's slow-entry ownership (owned captures retained for the callee, a
  borrowed final argument released after the call), consumed arguments, and
  release of intermediate partial applications;
- the simulator models boxed values: source float and string literals are
  immortal statics (no allocation), a source big integer allocates per
  evaluation, external boxed arguments and primitive results allocate exactly
  as the runtime does (every float, nonempty string and out-of-fixnum integer
  is one object, constructor results recursively), primitive inputs are read
  recursively and borrowed, and literal cases match with runtime IEEE semantics
  (NaN matches nothing, the two zeros match);
- independent simulator probes show four `mapInc` reuse hits with four
  allocations normally, zero hits and eight allocations under forced sharing,
  identical results, and balanced heaps in both modes;
- reuse through nested constructor cases: each mutually exclusive branch may
  take the one reset token, never across joins, and branches that do not use it
  release it;
- simulator probes for `filterNonZero` (four hits and four allocations normally,
  zero hits and six allocations under forced sharing) and a tree update (two
  hits and two allocations normally, zero hits and four forced), with the same
  results; the native program prints `3` and `9` for them in both modes;
- deterministic immortal literal pools in LLVM: each bit-distinct Float (so
  `+0`, `-0` and distinct NaNs stay separate) and each distinct nonempty UTF-8
  String is one static immutable object laid out like the runtime structs
  (checked by ABI assertions), the empty String is the immediate empty list, and
  repeated execution of a literal allocates nothing;
- typed primitive `Array` through the whole pipeline: the `Array :: Type -> Type`
  constructor, `primArrayNew`/`primArrayLength`/`primArrayGet`/`primArraySet`
  with independent Core signatures, bounded persistent reference semantics in
  the evaluators (out-of-range operations are stuck or structured errors, and
  runtime-fatal natively), erasure to pure LIR primitives with runtime arities
  2/1/2/3, `LValArray`/`CValArray` in the LIR and LCNF evaluators, and prelude
  `arrayNew`/`arrayLength`/`arrayGet`/`arraySet` wrappers; the set operation
  consumes its array and replacement and borrows its index in borrow
  inference, RC lint and RC insertion, so a shared array is retained before
  an update and a unique one is updated in place; the heap simulator models
  array objects with the runtime's copy-on-write semantics; LLVM calls the
  runtime helpers, and a native program checks unique, shared and heap-element
  updates with zero live objects;
- an owned copy-on-write `AmbArray` runtime: custom recursive tracing, bounds
  and type checks that abort loudly, borrowed `new`/`length`/`get`, and a
  consuming `set` that updates a unique array in place with no allocation and
  copies a shared one so other owners see it unchanged;
- strict C99, ASan/UBSan, zero-live-object, and normal/forced-share native gates;
- a bounded heap-heavy regression corpus (lists, a tree, a shared copy-on-write
  array, a closure, and boxed string, big integer and float primitives) whose
  `main` must equal 155 at eight stages: NbE, LIR, optimized LCNF, counted LCNF,
  the heap simulator with and without forced sharing, and the native executable
  with and without `AMB_RTS_FORCE_SHARE`; the simulator runs drain every object
  (19/19 normally with 4 reuse hits, 23/23 forced with none) and the pass order
  mirrors the driver's middle-end

Remaining:

- arbitrary generated heap programs beyond the fixed corpus.

### P6 — Optimization Without Semantic Drift

Land each pass independently behind lint and differential gates:

1. constant folding and known-constructor case reduction;
2. dead binding/argument removal with effect awareness;
3. shrinking and bounded inlining with SCC loop breakers;
4. case-of-case through join points;
5. dictionary and higher-kinded specialization with a fuel budget;
6. worker/wrapper scalar unboxing and CPR;
7. closed `Nat` optimization where representation escape analysis permits it.

Exit gate:

- optimized and unoptimized LCNF evaluate identically;
- native outputs remain identical;
- IR-shape tests prove intended allocation and indirect-call elimination;
- compile time and generated code size stay within recorded budgets.

Implemented:

- bounded platform-independent primitive folding through the independent LIR
  evaluator;
- transitive atomic constant propagation, known projection/case reduction, and
  effect-aware dead pure binding removal;
- whole-module dead-argument elimination for exact direct and tail calls,
  including cascading fixed-point removal, dictionary-arity updates, and
  first-class escape guards;
- complete alias resolution with deterministic/idempotent output;
- capture-free inlining of small non-recursive direct and tail calls, bounded to
  eight sites and 256 inserted nodes per caller;
- SCC, inline-hint, and code-size guards, including continuation preservation
  when an inlined non-tail callee ends in a tail call;
- public `(40 + 2) * 3` compilation reduces to a single native constant return;
- bounded case-of-case: a join whose body is exactly a case on its single
  result parameter is replaced by fresh, capture-free copies of that case at
  each producer jump. Guards: one to eight jumps, a continuation of at most 40
  nodes, at most 256 inserted nodes, and no recursive continuation; rejected
  candidates are counted and left byte-for-byte unchanged. Known-constructor
  producers then collapse to direct branch results after simplification, and
  calls stay at their original jump points;
- case-of-case through linear continuation spines: the join body may be a run
  of bindings (primitives, constructors, projections, direct and dynamic calls)
  ending in a case on the join's result or on the latest binding computed from
  it. The whole spine is cloned at each jump with the same budgets, so effect
  order is preserved; a case on an unrelated or already-consumed subject, nested
  control flow and returns are conservatively not candidates;
- multi-parameter case-of-case joins: a join with several parameters is a
  candidate when a case spine reaches any one of them; every parameter gets its
  own fresh alias at each jump with a simultaneous renaming (so swapped and
  duplicated arguments keep their parallel meaning), and the alias bindings count
  in the insertion budget;
- runtime dictionary arity is preserved from erasure through LIR and LCNF
  (`ldeclDictArity`/`funDictArity`), with lint rejecting inconsistent counts,
  and known over-applications are split into a saturated direct call plus an
  application so selector calls become visible;
- bounded dictionary specialization: calls whose leading dictionary arguments
  are pure recipes (nullary or already specialized instance-builder calls) go to
  deterministic clones `<name>$dict<N>`, with recursive calls resolved through
  the cache, nested instance shapes, partial-application captures, and removal of
  the dictionary evidence bindings left dead. Bounds: shape depth 4, 16 clones
  per target, 128 per module, rejected sites counted. Tests cover recursion, two
  dictionaries, nested shapes, shared and distinct keys, the bounds, and the
  inline/simplify path leaving no dynamic method call;
  specialized partial applications deliberately keep building their evidence
  eagerly to preserve divergence and strictness, even though the clone rebuilds
  the evidence when invoked (an accepted current cost).
- dictionary evidence assembled directly by constructors: a constructor whose
  fields are all recipes is itself a recipe (`DictCtor`), nested constructor and
  call shapes count toward the depth bound, clones rebuild children before
  parents, and dead pure constructor evidence is removed after a successful
  direct or tail specialization; partial applications still keep their evidence
  (constructors included) at the construction site;
- dictionary evidence assembled by partial applications: a partial application
  whose captures are all recipes is itself a recipe (`DictPap`, zero captures
  being a leaf), shapes are keyed by target and capture shapes, depth counts
  partial applications like calls and constructors, clones rebuild children
  before parents, and dead pure partial-application evidence is removed after a
  direct or tail specialization; a partial application of a dictionary consumer
  is still redirected with all its evidence kept at the construction site;
- bounded static scalar-argument workers (`Compiler.LCNF.WorkerWrapper`, run
  after dictionary specialization and before inlining): a saturated direct or
  tail call with an Int, Float or Char literal after the dictionary prefix goes
  to a worker `<name>$ww<N>` that drops those parameters and binds them to the
  literals before the original body, so simplification folds with them. Float
  keys use exact IEEE bits (so the two zeros and distinct NaNs are distinct),
  workers are shared per key, the original declaration keeps its ABI for partial
  applications and unknown callers, and generated workers are never specialized
  again, so the pass is idempotent. Bounds: 8 workers per target, 64 per module,
  worker body at most 40 nodes, rejected keys counted and left unchanged. Values
  stay boxed; this is not raw unboxing;

Remaining:

- known dynamic applications of dictionary methods and higher-kinded
  dictionaries;
- true raw `RI64`/`RF64`/`RChar` worker unboxing and CPR (the static scalar
  workers above keep boxed representations);
- stable optimization size/time benchmarks for the full prelude.

### P7 — Trusted Dependent Core Completion

Complete the trusted-language path in parallel with backend hardening:

1. global namespaces and deterministic environment validation;
2. dependent data declarations and constructor telescopes;
3. explicit Core `Case` with motives and branch refinement;
4. positivity checking;
5. termination certificates checked independently of the elaborator;
6. full surface-to-Core lowering for definitions, data, records, instances, and
   generated deriving helpers;
7. make `check --core` complete, then enable it by default after measuring cost.

Exit gate:

- every checked prelude declaration lowers and rechecks;
- deliberately corrupted elaborator outputs are rejected;
- the trusted checker remains independent of surface evaluation and elaboration.

Implemented:

- independent Core data declarations (`DataDecl`) with deterministic global
  namespaces (ordinary types, datatypes, constructors, definitions kept
  distinct, single constructor ownership);
- constructor telescope validation: sorted types, datatype result head and
  arity, uniform parameters with free indices, and explicit rejection of
  malformed parameter counts and short telescopes;
- conservative strict positivity per mutual SCC computed from the Core
  declarations, normalizing through definitions; nested recursion through
  another type constructor (`Rose` through `List`) is rejected until variance
  can be checked independently;
- qualified Core globals (`GlobalRef`): definitions, datatypes and
  owner-qualified constructors are distinct, unambiguous references, so a
  datatype and its constructor may share a spelling (`Pair`, `Unit`) while
  ordinary globals still may not reuse either;
- lowering of checked-context data metadata (`lowerDataDeclarations`):
  datatype types are rebuilt from the parameters and universe in `DataInfo`
  (the `contextTypes` entry of a same-spelled datatype is overwritten by its
  constructor), constructor types come from `contextTypes`, and the full
  prelude data environment, `Pair` and `Unit` included, lowers and validates
  with the `String` alias. Builtin `Void` is the kernel constant and is not
  lowered.

- explicit dependent constructor `Case` in the trusted Core: a scrutinee, an
  explicit motive over the datatype's index telescope and the value, and
  per-constructor alternatives with a binder count. The checker validates the
  scrutinee family, the motive's index and value binders (visibility and
  domain), exact exhaustiveness, constructor ownership and binder counts, and
  checks each branch at the constructor's own indices (so `VNil` is checked at
  `Zero` and `VCons` at `Succ n`). Iota reduction substitutes the fields in
  conversion. This is hand-built Core here; surface coverage is the limited
  adapter described below;
- literal/default and equality-proof cases: a literal case needs exactly one
  default, rejects overlapping patterns with runtime semantics (NaN matches
  nothing, the two zeros match), checks patterns against the scrutinee type
  (strings included), and reduces on literal scrutinees; a `Refl` case is
  J-style elimination with the motive `(right :: A) -> (proof :: Id A left
  right) -> Type u` and reduces on `Refl A x`, adding no axiom;

- first surface `Case` adapter (`lowerCheckedTerm`): a real elaborated
  explicit-motive case over a variable of a datatype with concrete parameters
  and indices that are distinct bound variables (flat constructor patterns of
  plain variables), or over a primitive or String type (literal patterns and a
  wildcard default), with unconditional branches, lowers to Core, checks
  against its declared type and reduces. The Core motive abstracts the index
  variables and the scrutinee (so a motive mentioning the target depends on
  its own value binder, not the outer variable), parameters are instantiated
  from the target type, hidden constructor existentials are replayed with the
  elaborator's naming and become Core branch binders, and index variables are
  refined to the constructor's indices inside each branch. Evidence:
  `explicitNat`, `listHead` over `List Nat`, `selfEq` over `Bool`, and
  `indexRefl` over an indexed `VecCore` whose cons branch binds a hidden
  index. Anything else is rejected explicitly, including a constant or
  repeated index and a pattern variable that shadows an index;
- surface equality elimination: a case over a variable proof of
  `Id A left right` with an explicit motive and one flat `Refl` branch lowers
  to the Core J-style case. The motive abstracts the right endpoint when it is
  a bound variable (a constant endpoint is left alone), the scrutinee is
  replaced by its motive binder, and the branch is refined with `Refl A left`
  for the proof and the left endpoint for a variable right endpoint. Evidence:
  `reflElim` over `Id Nat x y` and `fixedRefl` over `Id Nat Zero Zero`;
- irrefutable defaults: a variable or as-pattern default in a literal or
  equality case, and a wildcard, variable or as-pattern `Refl` branch, lower
  by substituting the bound name with the matched value (Core alternatives
  bind nothing); a branch binder shadows an outer name of the same spelling.
  Evidence: `literalDefault` (`other -> other`) and `reflVar` (`q -> q`). This
  is a slice, not full definition lowering;

Current limitations: checked value references reject a same-spelled datatype
and constructor (`Pair`, `Unit`), while type-oriented lowering still resolves
that spelling to the datatype. The case adapter does not yet handle
non-variable or repeated indices, two-argument `Refl` patterns, nested
patterns, or guards and `where` bindings. Full definition lowering needs
elaborator-resolved global tags for same-spelled constructor values.

Remaining: the surface `Case` forms above, full definition lowering, independent
termination certificates, and enabling `check --core` by default.

### P8 — Modules, Packages, FFI, and Separate Compilation

1. explicit export lists and private declarations;
2. `ambiguos.toml`, lockfiles, source roots, dependency graph, and cycle diagnostics;
3. content-addressed `.ambi` interfaces separating public and implementation hashes;
4. object-per-module compilation and deterministic symbol mangling;
5. safe and unsafe C FFI declarations with representation checks;
6. minimal package build, test, run, and clean commands.

Exit gate:

- changing a private body rebuilds only affected objects;
- changing a public signature rebuilds reverse dependencies;
- a multi-package application links reproducibly;
- FFI mismatch probes fail before linking.

### P9 — Tooling and Release Engineering

1. trivia-preserving CST and formatter stability;
2. incremental LSP diagnostics, hover, definition, references, rename, and holes;
3. source maps/debug locations in LLVM;
4. structured machine-readable diagnostics;
5. cross-platform CI, release archives, versioned interfaces, and migration policy;
6. benchmark dashboard for frontend, backend, runtime, memory, and artifact size.

Exit gate:

- editor operations remain responsive on the large-program corpus;
- formatting is idempotent;
- release artifacts reproduce from a clean checkout;
- compatibility failures produce actionable version diagnostics.

## 4. Immediate PR Queue

1. **Representation unboxing and CPR:** raw scalar workers and flat constructed
   results, building on the static scalar worker foundation.
2. **Core data/case checking:** complete constructor telescopes, dependent motives,
   positivity, and termination certificates.
3. **Generated heap differential corpus:** well-typed generated heap programs
   beyond the fixed corpus.

## 5. Progress Accounting

Each phase records:

- source and generated declaration counts;
- remaining unsupported syntax;
- linter and differential probe counts;
- native verifier/sanitizer status;
- peak memory, compile time, executable size, and runtime for stable benchmarks.

A phase is complete only when its exit gate is automated. A passing hand-written
example is progress evidence, not completion.
