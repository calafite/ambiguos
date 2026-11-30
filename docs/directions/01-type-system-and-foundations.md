# Core Type-Theoretic Choices & Trade-offs

> **Status**: Exploratory design document  
> **Scope**: Deep dive into Quantitative Type Theory (QTT), Equality/Axiom K/`SProp`, Universe Polymorphism, and Inductive/Coinductive Expressiveness + Termination, grounded in Ambiguos's current implementation.

---

## 1. Quantitative Type Theory (QTT: `0`, `1`, `ω` Grades)

Today, every binder in Ambiguos ([AST.hs](../../src/AST.hs#L136-L138)) carries only `Visibility` (`Explicit`, `Implicit`, `Instance`), not a usage multiplicity. If Ambiguos targets an LLVM + Perceus backend, the compiler needs to know **what can be erased** and **what is uniquely owned**.

### How QTT Works

Each variable binding in the context has a usage grade $\rho \in \{0, 1, \omega\}$ (forming a semiring under addition and multiplication):

- **`0` (Erased / Compile-time only)**: Must have **0 runtime uses**; may appear arbitrarily inside types and other `0`-graded subterms. Eliminated completely before codegen.
- **`1` (Linear / Unique)**: Must be used **exactly once** along every runtime control-flow path. Guarantees exclusive ownership at runtime.
- **`ω` (Unrestricted)**: Standard intuitionistic variable; can be used 0, 1, or many times.

```amb
-- Proposed QTT syntax mockup for Ambiguos
vappend :: {0 a :: Type} -> {0 n m :: Nat} -> Vec n a -> Vec m a -> Vec (addition n m) a
vappend VNil ys = ys
vappend (VCons x xs) ys = VCons x (vappend xs ys)

-- Linear resource handle: cannot be duplicated or dropped silently!
withFile :: String -> ((1 h :: FileHandle) -> IO (Pair (1 h' :: FileHandle) r)) -> IO r

-- Safe zero-copy array write (in-place when grade is 1)
writeArray :: {0 a :: Type} -> {0 n :: Nat} -> (1 arr :: MutArray n a) -> Fin n -> a -> MutArray n a
```

### Why `0` and `1` Matter for LLVM + Perceus

1. **User-Programmable Erasure (`0`)**:
   - Without `0`, compiling `Vec n a` forces the backend either to pass Peano `Nat` values at runtime (catastrophic overhead) or to rely on fragile whole-program heuristic erasure.
   - With `0`, `n :: Nat`, `a :: Type`, and equality proofs `(0 prf :: Id Nat x y)` are *guaranteed* erased by the type system.
   - **Soundness rule**: A `0`-graded scrutinee cannot be pattern-matched to produce a `1`/`ω` runtime value *unless* the type has at most one reachable constructor in the branch (e.g., matching a `0`-graded `Id` proof `Refl` or absurd `Void` elimination is fine because it yields zero runtime bits!).
2. **Linearity (`1`) + Perceus**:
   - Perceus already optimizes refcount-1 objects dynamically (`dup`/`drop` elision + reuse). Static `1`-linearity upgrades that from a runtime check (`if rc == 1`) into a **compile-time guarantee**:
     - Zero `dup` / `drop` instructions emitted for linear chains.
     - Safe in-place mutation (`MutArray`, `ByteBuf`, socket/file handles) inside pure-looking APIs without `unsafePerformIO`.

### Comparing Three Erasure / Linearity Options

| Option | Design | Pros | Cons | LLVM + Perceus Impact | Cost |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **A. Full QTT (`0`/`1`/`ω`)** | Semiring usage checking on `Pi`, `Lambda`, `Let`, `Case` (Idris 2 / Atkey) | Solves both erasure *and* safe in-place/linear resources uniformly | Harder ergonomics (linear splits across `case`/tuples, type error UX for "used 0/2 times"), touches elaboration & `Core` | **Best**: maximal RC elision + zero-cost indices + linear FFI | `High` |
| **B. `0`-Only Erasure (`@erased` / `0`)** | Two-point lattice `{0, ω}` (Lean-style erasure / Idris 1 `0`) | 80% of practical benefit (erases `Type`, indices, proofs) with ~25% of the typechecker complexity | Relies purely on dynamic Perceus `rc == 1` for in-place reuse; no linear file handles | **Very Good**: eliminates `Nat`/`Type`/`Id` runtime arguments | `Medium` |
| **C. Purely Heuristic Backend Erasure** | No surface grades; backend dead-arg / type-arg analysis | Zero surface syntax changes | Fragile across higher-order functions, type classes, and separate compilation | **Weak**: accidental runtime `Nat` retention breaks performance | `Low–Med` |

> **Design Caution**: Adding `1`-linearity without first having a clean `Core.Check` kernel and great error messages frequently frustrates users. Starting with **Option B (`0` + `ω`)** and reserving `1` (or uniqueness types) for a deliberate Phase 2 gives nearly all dependent-type performance wins at `Medium` cost.

---

## 2. Equality, Axiom `K` / UIP vs HoTT / Observational Equality

### Audit of Ambiguos Today

Let's look closely at [PatternCheck.hs](../../src/TypeChecker/PatternCheck.hs#L462-L542) and [Elaboration.hs](../../src/TypeChecker/Elaboration.hs#L68-L133):

1. In [Elaboration.hs](../../src/TypeChecker/Elaboration.hs#L68-L133), `Identity`, `Reflexivity`, `J`, and `Abort` all hardcode `Universe (UFixed (-1))` (`Type`). So propositional equality `Id A x y` currently only works for small types `A :: Type`, not `Type 0` or `Type u`.
2. In [checkIdentityCaseBranches](../../src/TypeChecker/PatternCheck.hs#L497-L533), when matching a scrutinee of type `Id typeA lhs rhs` against `Refl`, Ambiguos runs `unifyDependentIndices context Set.empty [(lhs, rhs)]`.
3. Look at [unifyDependentIndices](../../src/TypeChecker/PatternCheck.hs#L352-L353):
   - If `lhs` and `rhs` are already `alphaEquivalent` (e.g., `Id a y y`), `unifyDependentIndices` returns `Unified []` and accepts `Refl`!
   - Therefore, Ambiguos **already accepts Axiom K / Uniqueness of Identity Proofs (UIP)**:
     ```amb
     -- Valid under current PatternCheck.checkIdentityCaseBranches:
     uip :: {a :: Type} -> {x y :: a} -> (p q :: Id a x y) -> Id (Id a x y) p q
     uip Refl Refl = Refl
     ```
   - Matching `p` refines `x := y` (or `y := x`); matching `q :: Id a y y` against `Refl` succeeds via `alphaEquivalent` deletion (`y == y`), unifying `q := Refl a y`.
4. Note also: in [Evaluation/Primitive.hs](../../src/Evaluation/Primitive.hs), `J` only reduces when given `VRefl`; open `case` on neutral `Id` stays stuck (`NCase`), whereas `uip` makes all closed proofs of `Id a x y` propositionally equal.

### Three Coherent Paths Forward

```mermaid
flowchart LR
    Audit["Current PatternCheck.hs (Accepts diagonal Refl -> UIP/K)"]
    Audit --> Opt1["Option 1: Embrace UIP + FunExt / OTT"]
    Audit --> Opt2["Option 2: --without-K (Cockx Rules) -> HoTT"]
    Audit --> Opt3["Option 3: Add Impredicative SProp alongside Type"]
    Opt1 --> Opt3
```

#### Option 1: Embrace UIP + Functional Extensionality / Observational Type Theory (OTT)
- **Idea**: Make UIP an intentional pillar (like Lean 4, Idris 2, and Agda `--with-K`), and optionally move toward **Observational Type Theory** (Altenkirch–McBride–Swierstra) where equality `Id (A -> B) f g` computes structurally to `(x :: A) -> Id B (f x) (g x)` and `transport` on type constructors reduces canonically instead of getting stuck on `funext` axioms!
- **Pros**:
  - Software verification becomes dramatically simpler (`Vec` / `Fin` transport lemmas never pile up opaque `Id (Id ...)` terms).
  - Works seamlessly with `0`-erasure and `SProp` (equality proofs carry zero computational content).
  - OTT gives **canonicity with functional extensionality and propositional extensionality**, meaning closed terms still compute to values even after using `funext`!
- **Cons**:
  - Incompatible with Univalence / Homotopy Type Theory (where `Id Type Bool Bool` has two distinct proofs: `id` and `not`).
  - Full OTT requires modifying equality type formation and `J`/coerce reduction rules in the kernel (`Evaluation/`).
- **Cost**: `Low` to just document & keep UIP + add `funext` axiom; `High` for full computational OTT.

#### Option 2: K-Free Pattern Matching (`--without-K` / Jesper Cockx Rules)
- **Idea**: Modify [unifyDependentIndices](../../src/TypeChecker/PatternCheck.hs#L339-L437) so that unifying `(lhs, rhs)` during `Refl` / indexed GADT pattern matching **forbids deleting a reflexive constraint `x =?= x`** (the *Cycle* / *Deletion* restriction of Cockx–Devriese–Piessens, *Pattern Matching Without K*). Only constraints solving a distinct variable `x =?= t` (`x` not free in `t`) may discharge `Refl`.
- **Pros**:
  - Preserves compatibility with HoTT, Univalence, and Cubical extensions.
  - Strictly localized change in [PatternCheck.hs](../../src/TypeChecker/PatternCheck.hs) and constructor-index unification.
- **Cons**:
  - Breaks existing ergonomics (`uip`, and some naive dependent pattern matches on `Vec`/`Id` fail with "cannot unify `n` with `n` without K").
  - Notice: for `Nat`, `Bool`, `List` (types with decidable equality), Hedberg's theorem still proves UIP, so you end up writing Hedberg boilerplate in systems code.
- **Cost**: `Medium`.

#### Option 3: Dedicated Impredicative Proof-Irrelevant `Prop` (`SProp`)
- **Idea**: Introduce a distinct universe `Prop` (or strict `SProp`, like Coq `SProp` / Lean `Prop`) alongside predicative `Type 0, Type 1, ...`:
  - **Definitional Proof Irrelevance**: Any two inhabitants `p q :: P` where `P :: Prop` are *definitionally equal* in [Equality.hs](../../src/Evaluation/Equality.hs) (`areDefinitionallyEqual` returns `True` immediately without even evaluating `p` and `q`!).
  - **Impredicativity**: `(x :: A) -> P x` lives in `Prop` for *any* universe of `A` (solving "universe bump" headaches when quantifying over large types inside propositions).
  - **Subsingleton Elimination Guard**: Pattern matching on `P :: Prop` to produce a `Type` value is forbidden *except* for `Void` and `Id` (or `SProp` accessibility `Acc` if carefully restricted). Thus `Sigma (x :: A) (B x)` (computational data) is cleanly separated from `Exists (x :: A) (P x)` (erasable proof witness).
- **Pros**:
  - **Massive synergy with LLVM + Perceus**: Every `Prop` value is unconditionally erased (zero runtime representation, even without user `0` annotations!).
  - **Massive speedup in NbE**: Conversion checking skips normalizing proof subterms entirely.
- **Cons**:
  - Must carefully enforce the `Prop -> Type` elimination restriction in `PatternCheck.hs` (otherwise `Prop` impredicativity + large elimination breaks logical consistency via Girard's/Hurkens' paradox).
  - Duplication between `Pair`/`Sigma` vs `And`/`Exists`, `Either` vs `Or`, `Bool` vs `Prop` (the classic Lean/Coq "Bool vs Prop split").
- **Cost**: `Medium–High`.

---

## 3. Universe Polymorphism

### Audit of Ambiguos Today

In [AST.hs](../../src/AST.hs#L48-L53):
```haskell
data UniverseLevel = UFixed !Int | UVar !Int | UMax !UniverseLevel !UniverseLevel | USucc !UniverseLevel
```
In [TypeChecker/Universe.hs](../../src/TypeChecker/Universe.hs), `solveUnivConstraints` runs Bellman-Ford over `ULeq`/`ULt` constraints generated during a *single* top-level elaboration, ensuring there is no cycle like `Type : Type`. However:
1. Unsolved `UVar`s are not quantified as universe parameters on the resulting `Statement` or `DataInfo`; `universeLevelToInt (UVar _)` silently returns `-1` (`Type`), and `extractUniverseLevel` resolves unsolved `MetaVar`s to `UFixed (-1)`.
2. Built-in `Identity`, `Reflexivity`, `J`, `Abort` in [Elaboration.hs](../../src/TypeChecker/Elaboration.hs#L68-L133) hardcode `UFixed (-1)` (`Type`). You cannot even write `Id Type Nat Nat` unless `Type` were below `-1`—in fact, `Nat :: Type` (`UFixed (-1)`), while `Type :: Type 0` (`UFixed 0`), so `Id (Type 0) Nat Bool` fails today because `Identity` expects `A :: Type` (`UFixed (-1)`)!

### Where Floating Typical Ambiguity Breaks Down

As soon as users write libraries with higher abstractions:
- **Polymorphic `Id` / `Pair` / `List`**: `List Type` lives in `Type 0`, `List (Type 0)` lives in `Type 1`. Without universe polymorphism, you either duplicate `List` per universe or hit `UniverseInconsistency`.
- **Categorical / Algebraic Records**:
  ```amb
  -- Cannot be expressed cleanly without universe variables u, v:
  record Category.{u, v} :: Type (max (succ u) (succ v)) where
      Obj :: Type u
      Hom :: Obj -> Obj -> Type v
  ```
- **Monad Transformers**: `StateT s m a` when `m :: Type u -> Type v` needs level polymorphism or fails on `StateT (Type 0) IO Unit`.

### Options for Universe Polymorphism

1. **Prenex Level Polymorphism (`foo.{u, v}`, Lean / Rocq style)**:
   - Declarations carry an explicit or inferred list of universe level parameters `[u, v]`, instantiated at each call site (fresh `UVar`s solved locally, or explicit `.{0, 1}`).
   - Requires extending `Expression` / `Variable` with optional universe instantiation (`Var UniverseInst Identifier [UniverseLevel]`), updating [Quote.hs](../../src/Evaluation/Quote.hs) and [Equality.hs](../../src/Evaluation/Equality.hs) to compare level expressions symbolically (`max u (succ v)`).
   - **LLVM + Perceus impact**: Zero runtime cost (universes erase completely).
   - **Cost**: `Medium`.
2. **First-Class `Level` Type (Agda style)**:
   - Levels become terms of a primitive `Level` type (`lzero`, `lsuc`, `lmax`). Very expressive (can quantify over levels inside functions, `(u :: Level) -> ...`), **but** complicates NbE conversion and termination checking significantly.
   - **Cost**: `High`.

---

## 4. Inductive Expressiveness & Totality

### Inductive-Recursive (IR) & Inductive-Inductive (II) Types

- **Today**: Ambiguos supports **mutually inductive data declarations** (`checkMutualDataDeclarationsElab` in [Data.hs](../../src/TypeChecker/Declarations/Data.hs) + `checkPositiveGroup` in [Termination.hs](../../src/TypeChecker/Termination.hs)), where types in a clique can refer to each other strictly positively.
- **Inductive-Inductive (II)**: Defining a type and a family indexed by it simultaneously—most famously intrinsically typed syntax:
  ```amb
  -- Inductive-Inductive: Ty depends on Ctx, and Ctx's constructor Snoc takes a Ty!
  mutual
      data Ctx :: Type
      data Ty (g :: Ctx) :: Type
      ...
  ```
  - **Cost**: `Medium` (requires staging constructor elaboration alongside type-constructor elaboration in `Mutual.hs`).
- **Inductive-Recursive (IR)**: Defining a data type `U :: Type` simultaneously with a decoding function `El :: U -> Type` used inside `U`'s own constructors (e.g., dependent `Pi` codes `PiCode :: (a :: U) -> (El a -> U) -> U`).
  - **Cost**: `High` (requires interleaved positivity + termination checking while constructors are still being elaborated; notorious source of subtle kernel bugs).

### Coinduction / Codata vs `partial`

- **Today**: Ambiguos marks infinite/general recursion with `partial`, keeping it *un-unfolded* at compile time (`VNeutral (NVar name)` in [extendContextPartialDefinition](../../src/TypeChecker/Types.hs#L234-L246)) while evaluating it normally at runtime (`contextRuntimeEnv`). Notice how clean and sound that design already is!
- **Adding Coinduction (`codata` + copatterns)**:
  ```amb
  codata Stream (a :: Type) :: Type where
      head :: Stream a -> a
      tail :: Stream a -> Stream a

  natsFrom :: Nat -> Stream Nat
  head (natsFrom n) = n
  tail (natsFrom n) = natsFrom (Succ n)
  ```
  - **Pros**: Allows reasoning about infinite streams, bisimulation, and servers/state machines inside the *total* fragment.
  - **Cons**: Requires guardedness/productivity checking (or sized types), thunked representation in LLVM + Perceus (breaking strictness uniformity), and eta-expansion subtleties in `Equality.hs`.
  - **Recommendation**: For **Identity A / C / D**, keeping infinite processes under `partial` / `IO` (or explicit `Fuel` / `Thunk` wrappers) avoids a massive productivity checker while preserving kernel simplicity. Only **Identity B** strongly benefits from first-class copattern codata.

### Sized Types vs Current Size-Change Termination

**Audit of [Termination.hs](../../src/TypeChecker/Termination.hs)**:
Ambiguos's Lee–Jones–Ben-Amram (LJBA) size-change checker is already quite strong:
- Handles arbitrary lexicographic argument permutations and mutual cliques (`SizeMatrix`, `closeEdges`, idempotent self-loops `composeMatrix m m == m`).
- Recognizes rebuilt constructor shapes (`scopeShapes`) and bounded integer countdowns (`boundedScope` for `IntLt`/`IntLe`/`IntGt`/`IntGe` against literals with `IntSub`).

**Where Current LJBA Breaks**:
1. **Higher-order recursion** (rose trees):
   ```amb
   data Rose a = Node a (List (Rose a))

   size :: Rose a -> Nat
   size (Node _ children) = Succ (sum (map size children))
   ```
   In `callEdges` ([Termination.hs#L431-L434](../../src/TypeChecker/Termination.hs#L431-L434)), unapplied `Variable "size"` inside `map size children` produces an empty matrix `Map.empty`, so `size` is rejected as `NonTerminatingDefinition`!
2. **Computed decreases / division / merge sort**: `mergeSort xs` splitting `xs` via `splitHalf xs` loses structural `StrictlySmaller` provenance across helper calls.

**Options to Upgrade Totality**:

| Approach | How It Works | Pros | Cons | Cost |
| :--- | :--- | :--- | :--- | :--- |
| **1. Specialized Higher-Order / Positivity-Preserving Unfolding** | Recognize `map f xs` (or annotate `map` as size-preserving) or inline local `where` helpers like `go [] = Zero; go (c : cs) = addition (size c) (go cs)` | Idiomatic `where` workaround *already works*; annotating known container combinators is lightweight | Ad-hoc for user-defined containers | `Low` |
| **2. Well-Founded Recursion (`Acc` / `decreasing_by`)** | Library `data Acc` + structural recursion on the `Acc` accessibility proof, optionally automated by `omega` | 100% general (merge sort, quicksort, division) with **zero** new kernel rules! | Clunky without automation unless paired with `omega`/`byDecide` | `Low` (lib) / `Med` (sugar) |
| **3. Sized Types (`Nat< i`, MiniAgda / Agda `--sized-types`)** | Attach abstract size indices to inductive types so `map :: (a< i -> b) -> List (a< i) -> List b` propagates sizes automatically | Solves rose trees and higher-order recursion cleanly in types | Notoriously subtle soundness interactions with `Id`/infinity sizes (Agda had multiple soundness bugs with `--sized-types`!) | `High / Research` |

**Honest Assessment**: Avoid full **Sized Types** unless Ambiguos explicitly commits to **Identity B** research; **Well-founded `Acc` + local `where` helpers + optional `decreasing_by` measure sugar** gives 95% of the power at 10% of the soundness risk.
