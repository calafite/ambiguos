# 04 — Scaling Ambiguos to 100k+ LOC Codebases (M8)

## 1. Bottlenecks Observed in the Current Front-End

Inspecting `src/Module.hs`, `src/TypeChecker/Types.hs`, `src/TypeChecker/Unify.hs`, and `src/TypeChecker/Meta.hs` reveals five concrete scaling bottlenecks that will dominate compile time and memory once projects grow beyond ~5k–100k LOC:

1. **Full re-parsing & re-elaboration of imports (`src/Module.hs`)**:
   - Every invocation of `loadModuleWithGoals` (`app/Main.hs:170`) parses `prelude.amb` and every transitive import from raw text (`TextIO.readFile`, `parseProgramWith`) and runs `checkStatements` from scratch, using an ephemeral per-call `Map FilePath Context` cache.
2. **Quadratic `resolveInstanceDepth` candidate scanning (`src/TypeChecker/Unify.hs:226-258`)**:
   - `contextInstances :: Map Identifier [Identifier]` stores a flat list of all instances for a class (e.g., `Eq`). Every `resolveInstance` call loops over **every** candidate (`collectMatches` -> `tryCandidate` saving/restoring `ElabState` via `get`/`put` and unifying against `dom`), giving $O(N_{\text{inst}} \cdot \text{goal})$ work per method call!
   - `findLocalOrSuperclass` (`Unify.hs:260-332`) linearly scans `contextLocals :: [Identifier]` and runs BFS over `contextClassSuperclasses` without caching resolved local dictionaries.
3. **Un-indexed metavariable maps & redundant zonking (`src/TypeChecker/Types.hs:302-389`)**:
   - `metaSubst :: !(Map Int Expression)` and `metaRegistry :: !(Map Int MetaInfo)` use boxed balanced-tree `Data.Map.Strict.Map Int` instead of `IntMap`.
   - `zonkExpr` (`Types.hs:353-390`) re-traverses already-zonked subtrees without memoization or path compression, risking exponential blowup on deeply shared dependent types (DAGs turned into trees).
4. **In-memory `Map.union` context duplication (`src/Module.hs:136-148`)**:
   - `mergeContexts` merges 11 maps on every `import`, and `qualifyImport` rebuilds full map copies (`contextTypes`, `contextValues`, `contextEnv`, `contextRuntimeEnv`, `contextData`, `contextRecords`), including evaluating `contextEnv` / `contextRuntimeEnv` closures even for batch compilation where NbE evaluation of non-type-level bodies isn't needed.
5. **List-based `String` (`List Char`) and lack of $O(1)$ arrays (`prelude.amb:26`)**:
   - Large text/data workloads represented as linked `List Char` cells incur $24\text{ bytes/char}$ overhead and $O(N)$ indexing.

Milestone `M8` resolves all five systematically.

---

## 2. Binary Module Interface Format (`.ambi`)

Each compiled `.amb` module produces a sibling binary `.ambi` file (e.g. `.ambiguos-cache/prelude.ambi` or `build/Foo.ambi`) serialized cleanly with deterministic binary encoding (`Data.Binary` or a compact custom `Builder`/`Get` over `bytestring` — ~150 LOC with zero external serialization framework lock-in).

### 2.1 `.ambi` File Layout

```text
+-------------------------------------------------------+
| Magic: "AMBI" (4B) | ABI Version: u16 | Compiler Hash |
+-------------------------------------------------------+
| Source SHA-256 (32B)                                  |
| Interface Hash (32B)  -- hash of exports/types/data   |
| Body Hash (32B)       -- hash of LCNF unfoldings      |
+-------------------------------------------------------+
| Import Dependency Table [(ModulePath, InterfaceHash)] |
+-------------------------------------------------------+
| Exported Fixities & Qualified Aliases                 |
| Exported Type Signatures (contextTypes)               |
| Exported DataInfo & RecordInfo Tables                 |
| Exported Class Superclasses, Defaults & Instance Heads|
| Solved Module Universe Constraints                    |
| Inlineable LCNF Unfoldings & Spec Templates (M6/M7)   |
| Object Code Path + Symbol Table (@amb_<mod>_<fn>_fast)|
+-------------------------------------------------------+
```

### 2.2 Why `.ambi` Separates `InterfaceHash` from `BodyHash`
- **Typechecking & Early Cutoff**: If module `A.amb` edits the implementation body of `foo` (a non-inlined function) without changing its type signature, data definitions, or exported inlineable unfolding, `InterfaceHash(A)` **does not change**. Downstream modules `B.amb`, `C.amb`, ... skip re-parsing, skip re-typechecking, and only re-link against `A.o`!
- **`prelude.ambi` Cold Startup**: Loading `prelude` deserializes pre-elaborated `Context` + pre-lowered `LCNF` unfoldings directly in `< 5 ms` (instead of parsing and elaborating 527 lines of `prelude.amb` on every `ambiguos check` / `ambiguos compile` invocation).
- **Lazy `contextEnv` Reconstruction**: Exported definitions that are never unfolded during typechecking (opaque or non-inline definitions) do not need eager NbE `Value` closure construction at module load time; `contextEnv` entries can be constructed lazily on demand (`LazyMap`), saving both memory and startup CPU.

---

## 3. Incremental Build & Separate Compilation Graph

`ambiguos build` / `ambiguos compile` builds a module DAG:

```mermaid
flowchart TD
    DEP["Scan ImportStmt Headers -> Build Module DAG"] --> TOPO["Topological Sort + Cycle Check"]
    TOPO --> CHK{"Cached .ambi valid? (SourceHash == disk AND all Dep InterfaceHashes match)"}
    CHK -- "Yes (Cache Hit)" --> LOAD["Deserialize .ambi (< 5 ms) + Reuse .o"]
    CHK -- "No (Stale)" --> ELAB["Typecheck Against Imported .ambi Contexts"]
    ELAB --> OPT["Lower LIR -> LCNF -> Opt -> Perceus -> .ll -> clang -c -O2 -> .o"]
    OPT --> WRITE["Write .ambi (InterfaceHash + BodyHash + LCNF Unfoldings)"]
    LOAD --> LINK["Link All Module .o + amb_rts.o -> Native Binary"]
    WRITE --> LINK
```

- **Separate Object Emission (`.ll` → `.o`)**: Each module compiles to its own `.o` file (`clang -O2 -c Mod.ll -o Mod.o`). Cross-module calls use mangled symbol names `@amb_<module>_<ident>_fast` and `@amb_<module>_<ident>_clos`, with small/polymorphic/dictionary-taking functions exported as `LCNF` unfoldings in `.ambi` so `Specialize` (M7) still monomorphizes across module boundaries (e.g., `List.map` or `Eq.==` from `prelude`)!

---

## 4. Typechecker & Elaborator Scaling

### 4.1 Discrimination-Tree Indexing for Typeclass Instances (`TypeChecker/Unify.hs`)
Instead of storing `contextInstances :: Map Identifier [Identifier]` and trying every instance linearly via `tryCandidate`:
1. **Head Key Extraction**: Pre-index each `InstanceDeclaration` by a structural **discrimination tree** key on its head arguments:
   - e.g., `Eq Int` $\to$ `[Class "Eq", Prim PTInt]`
   - `Eq (List $0)` $\to$ `[Class "Eq", Con "List", Wild]`
   - `Eq (Pair $0 $1)` $\to$ `[Class "Eq", Con "Pair", Wild, Wild]`
2. **Trie Lookup**: Given goal `Eq (List (Pair Int Bool))`, `resolveInstanceDepth` walks the trie in $O(\text{type depth})$ — inspecting **only** `Eq (List a)` (1 candidate instead of 50+ instances), eliminating failed `ElabState` rollbacks (`get`/`put`)!
3. **Coherence Compatibility**: Overlap/coherence checks (`checkCoherence` in `Record.hs:224`) also query the same discrimination tree in $O(\text{depth})$.

### 4.2 Tabled Instance Resolution & Local Indexing
1. **Local Dictionary Map**: Maintain a per-class index alongside `contextLocals` (`Map Identifier [(Identifier, Expression)]`, keyed by class head), replacing the linear scan of `contextLocals` in `findLocalOrSuperclass` (`Unify.hs:260-285`).
2. **Resolution Memoization Table (Subgoal Tabling)**: Inside `ElabState`, cache `(zonkedGoal -> resolvedEvidence)` per local context scope. Repeated constraints like `Eq Int`, `Ord Int`, or `Monad IO` inside a `do`-block resolve in $O(1)$ table lookup rather than re-running superclass BFS and recursive constraint resolution!

### 4.3 `IntMap`, Path-Compressed Zonking & DAG Sharing (`Types.hs`, `Meta.hs`)
1. **`IntMap` for Metavariables**: Replace `Map Int Expression` (`metaSubst`) and `Map Int MetaInfo` (`metaRegistry`) with `Data.IntMap.Strict.IntMap` (~3–5x faster lookup/insert, smaller memory footprint).
2. **Memoized Zonking + Path Compression**:
   - Store a `zonkCache :: IntMap Expression` or compress chains `MetaVar i -> MetaVar j -> T` directly inside `metaSubst` when `zonk` resolves `i`!
   - During `zonkExpr`, short-circuit subterms with zero `MetaVar`s (tracked via a cheap `hasMeta :: Bool` bit or `freeMetas` cache) so ground types from `prelude` are returned in $O(1)$ without rebuilding AST nodes!
3. **Eliminating `contextLocals` List Scans**: Replace `contextLocals :: [Identifier]` append/lookup overhead with a compact `Seq` or `IntMap`/class-indexed structure.

---

## 5. Runtime Data Structures for Large Programs: Flat `Text` & CoW `Array a`

To support compiler-scale workloads (e.g. self-hosting parsers, JSON/regex engines, numerical kernels) without `List Char` blowup:
1. **Flat UTF-8 `Text` Primitives**:
   - Promote `AmbString` (`AMB_KIND_STRING`) as a first-class primitive type (`PrimType PTText` or fast `String` wrapper) with $O(1)$ byte/char length, $O(1)$ slicing (`owner`-refcounted zero-copy slice), and $O(1)$ indexed byte/UTF-8 operations, while retaining seamless `List Char` compatibility (`03-memory-perceus-and-rts.md`).
2. **Copy-on-Write Functional `Array a` (`AMB_KIND_ARRAY`) Backed by Perceus**:
   ```c
   typedef struct {
       AmbObj hdr;          // kind = AMB_KIND_ARRAY, num_ptrs = 0 (custom len trace in amb_free_slow)
       uint64_t len;
       uint64_t cap;
       AmbVal elems[];
   } AmbArray;
   ```
   - `primArraySet :: Array a -> Int -> a -> Array a`:
     - **If `hdr.rc == 1` (unique owner!)**: mutates `arr->elems[i] = new_val` **in place in $O(1)$ time and 0 allocations** (`dec` old element, `inc`/move new element)!
     - **If `hdr.rc > 1` (shared)**: copies into a fresh `AmbArray` (`rc = 1`) and `dec`s the old array.
   - Combined with Perceus borrow inference (`primArrayGet` borrows the array), pure functional code achieves **imperative $O(1)$ array performance** with zero unsafe mutation!
