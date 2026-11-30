# Surface Language, Data Representation, Effects & Modules

> **Status**: Exploratory design document  
> **Scope**: Evaluating effect architectures, flat data representations, record/typeclass ergonomics, and module/package/FFI design for Ambiguos, especially in light of an LLVM + Perceus backend.

---

## 1. Effects Architecture

Right now, Ambiguos handles effects via a primitive `IO :: Type -> Type` type constructor ([Primitives.hs](../../src/TypeChecker/Primitives.hs#L44-L56)), primitive `IO` ops (`primIOPure`, `primIOBind`, `primIOPutStrLn`, `primIOReadFile`, etc.), and a `Monad IO` instance in [prelude.amb](../../prelude.amb#L501-L506) powering `do`-notation. There is no mutable array/ref primitive, no exception/error effect, and no effect polymorphism beyond `Monad m =>`.

Three serious designs exist for evolving this:

### Design 1: Algebraic Effects & Handlers *(Koka / Effekt / Frank style)*

Effects are declared as operations (`effect State s`, `effect Fail`) and functions track an effect row `eff` in their arrow type (`a -[State s, IO]-> b`), discharged by `handle` blocks.

```amb
-- Algebraic effects mockup
effect State (s :: Type) where
    get :: s
    put :: s -> Unit

effect Fail where
    fail :: {a :: Type} -> String -> a

runState :: s -> (Unit -[State s | e]-> a) -[e]-> Pair a s
runState init action = handle action Unit with
    return x    -> \s -> Pair x s
    get () k    -> \s -> k s s
    put s' () k -> \_ -> k Unit s'
```

- **Pros**:
  - Composes cleanly without monad transformer boilerplate (`lift . lift`) or $O(n^2)$ `MTL` instance explosion.
  - **Perceus Synergy**: Koka proves that Perceus reference counting pairs remarkably well with algebraic effects via **evidence-passing translation** and tail-resumptive optimization (most `State`/`Reader`/`Ask` handlers never capture a continuation, compiling to fast direct calls; single-shot continuations don't clone frames).
- **Cons**:
  - **Dependent Type Interaction (Hard!)**: Can effectful expressions appear in types? If `f : (x :: A) -[State Nat]-> Type`, type equivalence and NbE become unsound or non-confluent unless types are restricted to the **pure** (`[]` effect) fragment—requiring a split or coercions between pure terms and effectful computations.
  - Requires row polymorphism (or effect set constraints) in `Unify.hs`, plus evidence-passing or multi-prompt delimited continuations in LLVM.
- **Cost**: `High`.

### Design 2: Monad Typeclasses + Transformers / `ReaderT IO` *(Haskell / Lean 4 style)*

Keep effects as normal pure values of type `m a` via [Monad](../../prelude.amb#L481-L483), extending `prelude.amb` with `MonadState`, `MonadExcept`, `StateT`, `ExceptT`, `ReaderT`, and `MonadIO`—possibly adopting Lean 4's `do`-notation extensions (`let mut` desugaring into `StateT` locally!).

- **Pros**:
  - **Zero changes to the NbE kernel or core type theory**: `IO a` and `StateT s IO a` are ordinary data/function types; purity in types is automatic (`IO a` has no `unsafePerformIO` escape).
  - Reuses Ambiguos's existing class + superclass + HKT machinery in [Declarations/Record.hs](../../src/TypeChecker/Declarations/Record.hs) and [Unify.hs](../../src/TypeChecker/Unify.hs).
  - Lean 4 demonstrates that `ReaderT Context IO` + local `let mut` syntax inside `do` gives imperative ergonomics while keeping the core tiny.
- **Cons**:
  - Transformer stacks allocate closure/dictionary wrappers unless aggressively specialized/inlined by the LLVM optimizer.
  - `MonadState s m` without functional dependencies (`| m -> s`) creates ambiguous type-class metas when `m` is polymorphic! (Adding functional dependencies or associated types to `class` becomes very desirable.)
- **Cost**: `Low–Medium`.

### Design 3: Linear / Uniqueness Local Mutation (`ST` / Perceus FBIP)

Externally pure computations encapsulate in-place mutation internally, either via a rank-2 `ST` region token (`runST :: ({s :: Region} -> ST s a) -> a`) or via **QTT `1`-linearity / Perceus FBIP** (`MutArray` threaded linearly).

```amb
-- Linear local mutation mockup (pure external signature!)
histogram :: Array (Fin 256) -> Array Int
histogram bytes = withMutArray 256 0 (\1 counts ->
    foldl (\1 acc b -> incrAt acc b) counts bytes)
```

- **Pros**:
  - Zero runtime effect handlers, zero heap-allocated monad binds, direct C-speed `memcpy`/in-place loops in LLVM.
  - Purely functional external types (`histogram :: Array ... -> Array Int`), so functions using local mutation remain **total and usable inside dependent types and proofs**!
- **Cons**:
  - Requires either `1`-linearity (QTT) or rank-2 region types (`runST`), neither of which exists yet.
- **Cost**: `Medium` (with `runST` or `MutArray` inside `IO`) to `High` (with full QTT `1`).

### Effect Design Comparison

| Criterion | Algebraic Effects | `Monad` / `ReaderT IO` | Linear `ST` / FBIP |
| :--- | :---: | :---: | :---: |
| **Compositional Ergonomics** | `++` | `+` (with `do` sugar) | `~` (best for data structures) |
| **Soundness with Dependent Types** | Complex (must isolate pure fragment) | Trivial (`m a` is pure data) | Trivial (pure external type) |
| **LLVM + Perceus Performance** | Good (with evidence-passing) | Medium (needs inlining/monomorphization) | **Optimal** (zero-overhead in-place) |
| **Complexity / TCB Impact** | `High` | `Low–Med` | `Med–High` |

> **Verdict**: **Design 2 (`Monad` + `ReaderT IO` + Lean-style local `let mut` in `do`) paired with Design 3 (`MutArray` / FBIP for hot inner loops)** fits Ambiguos far better than full algebraic effects unless Ambiguos explicitly chooses a Koka-style effect-research identity.

---

## 2. Data Structures & Language Ergonomics

### Moving `String` Off `[Char]` + Core Native Containers

Today in [prelude.amb](../../prelude.amb#L26) and [Elaboration.hs](../../src/TypeChecker/Elaboration.hs#L65-L66):
- `type String = [Char]`, and `LitString` synthesizes `List Char`—even though [AST.hs](../../src/AST.hs#L77-L78) already defines `PrimOp`s `StringAppend`, `StringLength`, `StringEq`, `StringIndex`, `StringSlice`, `StringToList`, `ListToString`.
- Representing `"hello"` as a linked list of boxed `Char` nodes wastes ~24–32 bytes per character and makes C FFI / file I/O painfully slow.

**Concrete Migration Path**:
1. **Opaque `String` / `Text` Primitive (`PrimType PTString`)**: Backed by refcounted UTF-8 byte slices (Perceus-managed `(rc, byte_len, utf8_bytes)` in LLVM; `Data.Text` in the Haskell evaluator).
2. **Literal & Pattern Ergonomics**: Keep `"abc"` typing to `String`, provide `toChars :: String -> List Char` / `fromChars :: List Char -> String` (already hinted by `StringToList`/`ListToString`!), and support string literal patterns (`case cmd of "quit" -> ...`) compiled to `primStringEq`.
3. **Standard Containers**:
   - `ByteArray` / `Bytes` (binary I/O, hashing, networking).
   - `Array a` (immutable O(1)-indexed refcounted array, with safe `get :: {n :: Nat} -> ArrayN n a -> Fin n -> a` or runtime-checked `get? :: Int -> Array a -> Maybe a`).
   - `HashMap k v` / `RBMap k v` (red-black / HAMT with Perceus FBIP in-place updates when `rc == 1`!).

### Record Ergonomics

Currently [Declarations/Record.hs](../../src/TypeChecker/Declarations/Record.hs) supports `record` definitions, `Point { px = 1, py = 2 }` literals, and `p.px` projections—but lacks update syntax and punning.

| Feature | Mockup | Notes | Cost |
| :--- | :--- | :--- | :--- |
| **Field Punning** | `Point { px, py }` | Desugars in `Parser/Normalize.hs` to `Point { px = px, py = py }` | `Low` |
| **Functional Update** | `p { px = 10 }` | Desugars to constructor rebuild copying unchanged fields; **FBIP bonus**: Perceus reuses `p` in place when `rc == 1`! | `Low` |
| **Nested Update** | `rect { origin.px = 10 }` | Desugars to nested record updates | `Low` |
| **Row / Anonymous Records** | `{ x :: Int \| r }` | Useful for JS/JSON/effects, **but** complicates unification and dependent field types (`Sigma`-style records) | `High` |

> **Recommendation**: Invest in punning + functional/nested updates for nominal records (`Low` cost, huge ergonomics + Perceus reuse), and skip row-polymorphic records unless pursuing algebraic effects.

### Automatic `deriving (Eq, Ord, Show, DecEq)`

Adding a `deriving (...)` clause to `data` and `record` declarations eliminates hundreds of lines of boilerplate like lines 155–283 of [prelude.amb](../../prelude.amb#L155-L283).

In a dependently typed language, **`deriving DecEq`** is uniquely transformative:
- [prelude.amb](../../prelude.amb#L21) *already* defines `data Dec p = Yes p | No (p -> Void)`!
- Generating `decEq :: (x y :: MyType) -> Dec (Id MyType x y)` automatically gives users:
  1. Runtime equality testing **and** a constructive `Id` proof (or refutation `-> Void`) in one match!
  2. Automatic `Eq` derived from `DecEq` (`isYes (decEq x y)`), plus easy `with`/`case decEq x y` refinements in dependent functions without hand-writing constructor-by-constructor boilerplate.
- **Cost**: `Medium` (synthesizes standard clauses into `TypeChecker`—zero kernel trust needed if checked by `Core.Check`!).

### Lawful Type Classes

Because Ambiguos already compiles `class` declarations into `RecordDeclaration`s ([Declarations/Record.hs#L138-L167](../../src/TypeChecker/Declarations/Record.hs#L138-L167)), adding **erasable law fields** requires almost no architectural detour:

```amb
class Semigroup a => Monoid a where
    empty :: a
    0 leftId  :: (x :: a) -> Id a (empty <> x) x
    0 rightId :: (x :: a) -> Id a (x <> empty) x
```

- **Pros**: Laws become first-class verified contracts; generic algorithms (`foldMap`, `parMap`) can rely on associativity/identity inside proofs!
- **Cons & Trade-off**: Every existing `instance Monoid Foo` must now supply proofs (or omit them only if Ambiguos splits `Monoid` vs `LawfulMonoid`, or defaults to `sorry`/optional laws in `partial` code). Splitting `class` (computational) vs `Lawful` subclass (`class Monoid a => LawfulMonoid a`) avoids breaking casual programming while enabling verified libraries.

---

## 3. Modules, Packages & FFI

### Visibility & Encapsulation

Currently in [Module.hs](../../src/Module.hs#L85-L106), `ImportSelective` and `ImportHiding` only filter what an *importer* brings into scope; a module cannot hide its own internal helpers, constructors, or representation invariants.

- **`private` / `export` Lists**: Allow modules to hide helper functions and keep data constructors private (exporting type name `Token` without its constructor, forcing construction through smart constructors that enforce invariants!).
- **`opaque` / `abstract` Definitions**: Essential for proof performance! Marking a large proof or helper `opaque` prevents NbE (`VGlued`) from unfolding its body during conversion checks while keeping its type visible (and keeping `Core.Check` fast).
- **Cost**: `Low–Medium`.

### Parameterized Modules *(Agda / ML style)* vs Type Classes

Ambiguos enforces global instance coherence in [Unify.checkCoherence](../../src/TypeChecker/Declarations/Record.hs#L261-L280), rejecting overlapping instances. That raises the classic Haskell question: *what about `Monoid Int` under `(+)` vs `(*)`?*

- **Parameterized Modules**:
  ```amb
  module SortedList (a :: Type) (ord :: Ord a) where
      insert :: a -> List a -> List a
      ...
  ```
  - **Pros**: Solves local/multiple instances cleanly, shares `{a, ord}` parameters across dozens of definitions without repeating constraints, and maps directly to record/dictionary passing at the module level.
  - **Cons**: Slight syntax complexity (`import SortedList Int revOrd as RevList`); interacts with `Module.hs` caching (must parameterize module contexts rather than storing flat `Map FilePath Context`).
  - **Cost**: `Medium`.

### C FFI Safety Boundaries

For **Identity A** (and practical tooling), Ambiguos needs C interop (`foreign import ccall "strlen" c_strlen :: ...`). Unchecked C calls can segfault, mutate aliased memory, or return bogus `Id` proofs—**so FFI must be quarantined from the pure total kernel**:

1. **Quarantine Rule**: Foreign imports must return `IO a` (cannot run during compile-time NbE type checking!) and carry an explicit `extern` / `unsafe` marker so callers can audit `TCB` boundaries.
2. **Pure C Wrappers (`@[pure_ffi]`)**: Only permitted for genuinely pure, terminating C math/hash functions (`sin`, `blake3`), explicitly flagged as *trusted axioms* (just like `partial` or `primFloatSin`).
3. **Perceus FFI ABI**: Pass owned (`1`) vs borrowed (`@borrow`) annotations across FFI so C helpers don't double-free or leak Perceus refcounted `String`/`ByteArray` pointers.

### Minimal Package Layout (`ambiguos.toml`)

Right now [Module.hs](../../src/Module.hs#L37) resolves imports only against `takeDirectory entry : ["."]`. Scaling beyond single-folder projects needs:

```toml
[package]
name = "my-parser"
version = "0.1.0"
edition = "2026"
source_dirs = ["src"]

[dependencies]
std = { git = "https://github.com/...", rev = "..." }
```

- Plus **binary/serialized `.ambi` interface files** (caching typechecked `Context` summaries + `CoreExpr` IR per module hash) so `ambiguos check` and LSP don't re-typecheck `prelude.amb` on every edit.
- **Cost**: `Medium` (serialization + content hashing of `Context`).
