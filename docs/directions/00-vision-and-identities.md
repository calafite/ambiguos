# Strategic North Stars & Language Identities

> **Status**: Exploratory design document  
> **Scope**: Positioning Ambiguos among dependently typed languages, comparing four coherent long-term identities, and mapping feature alignment against an eventual LLVM + Perceus native backend.

---

## 1. Where Ambiguos Stands Today

Ambiguos has already crossed the hardest threshold in language implementation: it has a complete, self-contained, warning-free (`-Wall`) dependently typed frontend, elaborator, glued NbE kernel, interactive proof loop, and test suite.

### Concrete Codebase Baseline

| Subsystem | Location | Size (LOC) | Current Capabilities |
| :--- | :--- | ---: | :--- |
| **Core AST & Modules** | [AST.hs](../../src/AST.hs), [Module.hs](../../src/Module.hs), [Pretty.hs](../../src/Pretty.hs) | ~873 | Core `Expression`, `Statement`, `UniverseLevel`, fixity-aware formatter, transitive `.amb` imports (`qualified`, `as`, selective, `hiding`) |
| **Lexer, Layout & Parser** | [Lexer.hs](../../src/Lexer.hs), [Layout.hs](../../src/Layout.hs), `src/Automata/*`, `src/Parser/*`, [PatternMatch.hs](../../src/PatternMatch.hs) | ~2,308 | Regex → NFA → DFA lexer, Haskell offside rule, recursive-descent parser, fixity parser, clause/guard/`where` pattern compiler |
| **TypeChecker & Kernel Logic** | `src/TypeChecker.hs`, `src/TypeChecker/*` | 5,453 | Bidirectional elaboration, pattern unification (`Meta.hs`), floating `UVar` solver (`Universe.hs`), classes/superclasses/coherence (`Record.hs`, `Unify.hs`), indexed GADT & `Refl` checking (`PatternCheck.hs`), `:split` (`CaseSplit.hs`), strict positivity & Lee–Jones–Ben-Amram size-change termination (`Termination.hs`) |
| **Glued NbE & Substitution** | `src/Evaluation/*`, `src/Substitution/*` | 1,703 | De Bruijn level (`NLevel`) capture-avoiding quotation, lazy glued evaluation (`VGlued`), true WHNF (`evaluateWeakHeadNormalForm`), `IO` primitive runner |
| **CLI, REPL & Tests** | `app/*`, `test/*`, [prelude.amb](../../prelude.amb) | ~3,798 | `check`/`format`/`run`/REPL (`:hole`, `:split`, completion), property & regression suites |
| **Total (`src/` / Repo)** | — | **10,949 / 14,135** | Compact enough for one engineer to hold in their head |

### What Makes Ambiguos Distinctive Today

1. **Predicative CiC with Floating Universes**: Bare `Type` (`UFixed (-1)`) sits below `Type 0` (`UFixed 0`), and `UVar` constraints (`ULeq`, `ULt`) are solved per elaboration via Bellman-Ford negative-cycle detection in [Universe.hs](../../src/TypeChecker/Universe.hs).
2. **Glued NbE (`VGlued`)**: Unlike naive NbE evaluators that lose top-level definition names upon unfolding, [Evaluation/Value.hs](../../src/Evaluation/Value.hs) retains folded neutral heads (`VGlued (NVar ident) unfolded`) so types and mismatch diagnostics keep showing `addition x y` instead of expanded recursor bodies.
3. **Ergonomic Surface + Proof Assistant Primitives**: Haskell-like offside syntax, boolean/pattern guards, `where` clauses, records with `.field` projections, higher-kinded type classes with superclasses, named typed holes (`?goal`), and `:split` case generation with impossible-branch pruning ([CaseSplit.hs](../../src/TypeChecker/CaseSplit.hs)).
4. **Honest Current Boundaries**:
   - **No Trusted Core Separation**: Surface elaboration, unification, and checking share [AST.Expression](../../src/AST.hs#L133-L156); the entire ~5.4k LOC `TypeChecker` is effectively inside the Trusted Computing Base (TCB).
   - **UIP / Axiom K by `Refl` Matching**: [checkIdentityCaseBranches](../../src/TypeChecker/PatternCheck.hs#L462-L542) allows matching `Refl` when `lhs` and `rhs` unify even diagonally (`x = x`), committing Ambiguos to Axiom K / UIP.
   - **No Quantified Universe Polymorphism**: `Id`, `Refl`, `J`, and `Abort` in [Elaboration.hs](../../src/TypeChecker/Elaboration.hs#L68-L133) hardcode `Universe (UFixed (-1))`, and `UVar`s are not generalized across definitions.
   - **No Erasure Discipline & Boxed `String`**: `type String = [Char]` in [prelude.amb](../../prelude.amb#L26), no `0`-erasure annotations, and no native compiler backend yet.
   - **AST Drops Comments**: `ambiguos format` discards comments because there is no trivia-preserving CST.

---

## 2. Four North-Star Identities (and Coherent Hybrids)

Ambiguos sits at a classic fork in dependent type theory. Trying to maximize *systems performance*, *foundational mathematics*, *push-button SMT automation*, and *tiny-kernel minimalism* simultaneously produces an incoherent, bloated language. Choosing a primary North Star clarifies every downstream design decision.

```mermaid
flowchart TD
    Now["Ambiguos Today (~11k LOC src, Glued NbE, GADT+Refl, Classes, SCT)"]
    Now --> A["Identity A: Verified Functional Systems (Lean 4 / Idris 2)"]
    Now --> B["Identity B: Mechanized Mathematics (Agda / Rocq)"]
    Now --> C["Identity C: Everyday Refinement-Verified (F* / Dafny / LiquidHaskell)"]
    Now --> D["Identity D: Minimalist Auditable Reference (~12k LOC Freeze)"]
    A -. "Hybrid A+D: Lean-lite" .- D
    A -. "Hybrid A+C: Safe Systems + Omega" .- C
    B -. "Hybrid B+D: Minimalist Agda" .- D
```

### Identity A: Verified Functional Systems Language
*Reference cousins: **Lean 4**, **Idris 2**, **ATS** (for linear memory).*

- **Core Thesis**: Ambiguos is a practical compiled programming language with an **LLVM + Perceus** backend where dependent types and proofs verify critical invariants (array bounds, protocol state machines, serialization formats, AST passes), while everyday application logic runs with zero proof overhead.
- **What It Optimizes For**: Runtime throughput, deterministic memory reuse (Functional But In-Place / FBIP), explicit compile-time erasure (`0`-grade arguments), linear resources (`1`-grade handles/arrays), C FFI interoperability, and an ergonomic `IO`/effects story.
- **What It Deliberately Sacrifices**: HoTT/Univalence compatibility (embracing UIP/K and proof-irrelevant `Prop` is strictly better for systems code), exotic foundational axioms (impredicative hierarchies beyond `Prop`), and heavy tactic-first theorem proving culture (favoring `DecEq`, reflection, and `simp`/`omega` over interactive Rocq scripts).
- **LLVM + Perceus Synergy**: **Maximum**. QTT (`0` erases type/proof witnesses completely before IR; `1` eliminates `dup`/`drop` reference-count traffic and guarantees in-place mutation in `Array`/`Text`).

### Identity B: Mechanized Mathematics & Proof Assistant
*Reference cousins: **Agda**, **Rocq (Coq)**, **Lean 4 (Mathlib)**.*

- **Core Thesis**: Ambiguos is a foundational proof assistant optimized for formalizing algebra, category theory, type theory, and verified compiler metatheory—with a tiny auditable `Core.Check` kernel and rich equational/tactic tooling.
- **What It Optimizes For**: Universe polymorphism (`Category.{u, v}`), inductive-recursive / inductive-inductive families, coinductive streams with copatterns, quotient types, strict `Prop` (`SProp`) or `--without-K` (HoTT), and a tiny independent kernel checker (~350 LOC).
- **What It Deliberately Sacrifices**: Raw runtime C-level systems performance, linear resource typing (`1`-grade), FFI ergonomics, and native low-level memory layout control (NbE + bytecode/interpreted or simple GHC/LLVM extraction suffices).
- **LLVM + Perceus Synergy**: **Low-to-Medium**. A fast native evaluator helps `byDecide`/reflection proofs run quickly, but Perceus linearity (`1`) and unboxed mutable arrays add compiler complexity that math users rarely need.

### Identity C: Everyday Verified / Refinement-Flavored Language
*Reference cousins: **F\***, **Dafny**, **LiquidHaskell**, **Verus**.*

- **Core Thesis**: Dependent types feel too painful when every `Vec (n + 1) a` vs `Vec (1 + n) a` requires manual `additionCommutative` lemmas. Ambiguos embeds decidable refinement predicates (`{x :: Int | x >= 0}`) and built-in decision procedures (`omega` Presburger arithmetic, congruence closure, optional SMT-lite) so routine invariants prove themselves.
- **What It Optimizes For**: Developer velocity in writing *verified real programs* without becoming a proof engineer; automatic discharge of integer bounds, non-emptiness, and simple algebraic equalities.
- **What It Deliberately Sacrifices**: Tiny TCB (unless solvers emit checkable proof terms—which is hard for SMT, easier for `omega`/congruence closure), complete foundational generality (solvers privilege `Int`/`Nat`/bitvectors/arrays over arbitrary higher-order math), and predictable manual proof control when automation gets stuck.
- **LLVM + Perceus Synergy**: **High**. Static refinement proofs (`i < len`) justify omitting runtime bounds checks in LLVM IR while keeping Perceus refcounting safe.

### Identity D: Minimalist Auditable Reference Language
*Reference cousins: **Minilang / Andromeda / Cedille / Miniature Idris**.*

- **Core Thesis**: Ambiguos's superpower is that `src/` is ~11k LOC—readable in a weekend by one person. Freeze core language complexity near current size, separate a ~350-LOC `Core.Check` kernel, fix current rough edges (`String`, record updates, module exports, CST formatter), and push new abstractions into libraries and minimal elaboration reflection rather than new kernel primitives.
- **What It Optimizes For**: Conceptual clarity, pedagogical value, low maintenance burden for a solo/small team, zero feature bloat, and rock-solid soundness.
- **What It Deliberately Sacrifices**: Competitive ecosystems (no heavyweight SMT solver, no full Koka effect runtime, no huge tactic language, no full QTT unless kept minimal).
- **LLVM + Perceus Synergy**: **Selective**. Compatible with a clean minimal LLVM + Perceus backend *only if* erasure stays simple (e.g., `@erased`/`0` or type-directed erasure without full linear `1` type checking).

### Recommended Hybrid Sweet Spots

1. **Hybrid A + D ("Lean-lite Systems Core")**: Pair **Identity A**'s runtime ambitions (LLVM + Perceus, `Text`/`Array`, C FFI, `@erased`/`0` erasure, optional `1` linearity later) with **Identity D**'s discipline (tiny `Core.Check`, UIP + `SProp`, small `omega`/reflection library instead of external Z3 dependency).
2. **Hybrid A + C ("Automated Verified Systems")**: Add `omega` + congruence closure generating proof terms for `Core.Check` on top of QTT + Perceus, eliminating the `addition n 1` tax in `Vec`/slice code without sacrificing kernel soundness.

---

## 3. Strategic Decision Matrix

Legend: `++` Strong fit / core pillar · `+` Good fit · `~` Neutral / optional · `-` Tension / unnecessary cost · `XX` Direct conflict.

| Candidate Feature | Id A: Systems | Id B: Math / PA | Id C: Refinement | Id D: Minimalist | LLVM + Perceus Synergy | Soundness / TCB Impact | Cost |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- | :--- |
| **Tiny `Core.Check` kernel (~350 LOC)** | `+` | `++` | `+` | `++` | Clean IR lowering boundary | **Huge positive**: isolates elaborator bugs | `Medium` |
| **QTT `0` (compile-time erasure)** | `++` | `+` | `+` | `+` | **Critical**: strips `Type`/`Id`/`Nat` indices | Low (must forbid matching `0` in `ω` data) | `Medium` |
| **QTT `1` (linearity / FBIP)** | `++` | `-` | `+` | `-` | **High**: drops RC traffic, safe mutation | Medium (affine/linear split + drops) | `High` |
| **Embrace UIP/K + `SProp`** | `++` | `~` (non-HoTT) | `++` | `+` | **High**: `SProp` erased identically to `0` | Medium (`SProp` large-elim guard) | `Medium` |
| **K-free (`--without-K`) for HoTT** | `-` | `++` (HoTT) | `-` | `~` | Neutral (extra `transport` overhead) | Low (restricts `PatternCheck.hs`) | `Medium` |
| **Prenex Universe Polymorphism** | `+` | `++` | `~` | `-` | Erased completely before codegen | Medium (level substitution & `UMax`) | `Medium` |
| **Refinement Types + `omega`/SMT** | `+` | `~` | `++` | `-` | **High**: elides bounds checks in LLVM | **High** unless proof-producing | `High` |
| **Algebraic Effects + Handlers** | `++` | `-` | `+` | `-` | Requires evidence-passing or stack/CPS | **High** if effects leak into types | `High` |
| **`ReaderT IO` / Linear `ST` + Perceus** | `++` | `~` | `+` | `++` | **Maximum**: zero runtime handler cost | Low (uses existing `Monad`/`IO`) | `Low–Med` |
| **Flat UTF-8 `Text` + `Array a`** | `++` | `~` | `++` | `+` | **Critical**: `[Char]` kills cache/FFI | Low (trusted primitives or `Fin` API) | `Low–Med` |
| **CST + Incremental LSP + `:split`** | `++` | `++` | `++` | `+` | Independent of backend | Zero (tooling only) | `Med–High` |
| **Inductive-Recursive / Codata** | `~` | `++` | `-` | `-` | Codata needs lazy/thunked representation | High (positivity + productivity) | `High` |

---

## 4. Recommended Sequencing Principle

Regardless of which North Star is chosen, **three foundational investments pay dividends across almost all identities**:

1. **Separate `Core.Check` early** (`Medium` cost): Before adding tactics, `omega`, QTT, or backend lowering, draw a clean line between untrusted elaboration and a ~350-LOC core checker.
2. **Decide Equality & Universes once** (`Medium` cost): Either intentionally embrace UIP + `SProp` (for A/C) or restrict `PatternCheck.hs` to `--without-K` (for B-HoTT), and generalize `Id`/`J`/`Abort` beyond `UFixed (-1)`.
3. **Fix everyday ergonomics & data early** (`Low–Medium` cost): Flat `String`/`Text`, `Array`, record updates/punning, `deriving`, and CST-based formatting make Ambiguos pleasant to write at *any* scale.

The remaining three documents examine these choices in technical detail:
- [01-type-system-and-foundations.md](./01-type-system-and-foundations.md) — QTT, Axiom K / UIP / `SProp`, Universe Polymorphism, and Induction/Termination.
- [02-language-features-and-effects.md](./02-language-features-and-effects.md) — Effects, Data Representation, Record/Class Ergonomics, Modules & FFI.
- [03-proof-ergonomics-and-tooling.md](./03-proof-ergonomics-and-tooling.md) — Trusted Core Kernel, Proof Automation Ladder, CST & LSP.
