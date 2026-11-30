# Proof Automation, Trusted Core & IDE Tooling

> **Status**: Exploratory design document  
> **Scope**: Separating a tiny trusted `Core.Check` kernel from elaboration, building a principled proof-automation ladder, and designing a comment-preserving CST + incremental LSP.

---

## 1. Tiny Independent Kernel Checker (`Trusted Computing Base` Separation)

### The Architectural Problem Today

Right now, Ambiguos's type checker (`src/TypeChecker.hs` + `src/TypeChecker/*`) totals **5,453 LOC** and performs two fundamentally different jobs inside the same `Elab` monad and on the same [AST.Expression](../../src/AST.hs#L133-L156):

1. **Untrusted / Heuristic Elaboration**: Synthesizing implicit `{...}` arguments, solving higher-order pattern unification metavariables (`MetaVar`), deferring & searching typeclass dictionaries (`Unify.hs`), desugaring operators (`Operators.hs`), checking `CaseSplit` holes, solving `UVar` constraints, and emitting rich mismatch diagnostics.
2. **Foundational Soundness Checking**: Verifying that every elaborated term truly inhabits its claimed type under the rules of Predicative CiC, strict positivity, universe stratification, and termination.

Because these share one pipeline, **any bug in metavariable zonking, deferred instance resolution, or pattern-branch refinement could silently accept an unsound proof** (e.g., an inhabitant of `Void` or `Id Nat Zero (Succ Zero)`).

### Target Architecture: ~350-LOC `Core.Check`

Separating an independent `Core` language and `Core.Check` kernel turns the entire elaborator—and any future `simp`, `omega`, tactic DSL, or `deriving` macro—into **untrusted proof/term producers**:

```mermaid
flowchart LR
    Surf["Surface AST / CST"] --> Elab["Elaborator (Metas, Classes, Tactics, omega, simp)"]
    Elab -->|"Emits explicit CoreTerm"| Kernel["Core.Check (~350 LOC TCB)"]
    Pos["Positivity + Termination"] --> Kernel
    Kernel <-->|"Conversion"| NbE["Glued NbE Kernel (Evaluation.*)"]
    Kernel -->|"Verified"| Ctx["Global Context"]
    Ctx --> LLVM["LLVM + Perceus Backend"]
```

**What `CoreTerm` Removes** (compared to `AST.Expression`):
- **No** `MetaVar`, `Hole`, `Located`, `Annotation`, `Tuple`, `RecordLiteral`, or `Projection` (records compile to `Data` constructors + projection eliminators).
- **No** `Implicit` / `Instance` inference (all arguments are explicit positional applications, carrying only optional `0`/`1`/`ω` usage grades if QTT is adopted).
- **No** nested patterns, guards, or `where` clauses (only flat shallow `Case` over constructors/literals/`Refl` with explicit motive).

**What `Core.Check` (~350–450 LOC) Verifies**:
1. Pure bidirectional `infer` / `check` on `CoreTerm` (`Var`, `Universe`, `Pi`, `Lam`, `App`, `Let`, `Case`, `Id`, `Refl`, `J`, `Void`, `Abort`, `Lit`, `PrimType`, `PrimOp`).
2. Strict definitional conversion via `Evaluation.areDefinitionallyEqual` (glued NbE).
3. Explicit universe level checks (`ULeq` / `ULt`) without solving metas.
4. Shallow `Case` exhaustiveness & `Refl` index consistency (either with K or `--without-K`).
5. Paired with `Termination.checkPositiveGroup` + `checkMutualTermination` (or isolated `Core.Termination`).

- **Soundness Payoff**: Bugs in tactics, `omega`, `deriving`, or instance search **become loud kernel rejections (`InternalCoreError`) instead of silent soundness holes**.
- **Cost**: `Medium` (designing `CoreTerm` + lowering pass from elaborated `Expression` + writing `Core.Check`).

---

## 2. Proof Automation Ladder

Writing dependent proofs in Ambiguos today (as in [bindings.amb](../../bindings.amb) and [prelude.amb](../../prelude.amb#L380-L393)) relies on manual `Refl`, `J`, `cong`, `symmetry`, and `transitivity` calls. We can scale proof ergonomics incrementally across four distinct levels—choosing exactly where to stop based on Ambiguos's target identity.

### Level 0: Pure Library Today *(Zero Compiler Changes)*

Ambiguos already supports custom infix operators (`infixl`, `infixr`, `infix`). An Agda-style equational reasoning library works **out of the box today** (or with `infix` mixfix helpers):

```amb
-- Level 0: Pure library equational reasoning combinators (works in today's Ambiguos)
infixr 2 ==<
infixl 3 >==

(==<) :: {a :: Type} -> (x :: a) -> {y :: a} -> Id a x y -> Id a x y
(==<) _ prf = prf

(>==) :: {a :: Type} -> {x y z :: a} -> Id a x y -> Id a y z -> Id a x z
(>==) = transitivity

qed :: {a :: Type} -> (x :: a) -> Id a x x
qed x = Refl a x
```

- **Cost**: `Low` (pure `.amb` stdlib).
- **Best for**: All identities (immediate win).

### Level 1: Proof by Reflection on NbE (`byDecide` / `Dec`)

Because Ambiguos has a fast glued NbE evaluator, any decidable property `p :: Dec P` (using [Dec](../../prelude.amb#L21)) or boolean decision function `checkP :: A -> Bool` with a soundness theorem `sound :: (x :: A) -> Id Bool (checkP x) True -> P x` can be discharged automatically at compile time:

```amb
-- Concept: `decide` evaluates `decEq a b` via NbE during elaboration
-- and splices the resulting `Yes prf` witness directly into CoreTerm!
example :: Id Nat (addition 12 30) 42
example = byDecide   -- elaborates to `Refl Nat 42`
```

- **Why It Fits Ambiguos**: Zero new TCB! `byDecide` just runs NbE to produce a concrete `CoreTerm` (`Yes prf` or `Refl`) and hands it to `Core.Check`.
- **Cost**: `Low–Medium`.

### Level 2: Built-in Solvers (`simp`, `omega`, Congruence Closure)

For **Identity A** (Systems) and **Identity C** (Refinement), the #1 friction point in dependent types is arithmetic index plumbing (`Vec (addition n 1) a` vs `Vec (Succ n) a`, or `i < n` bounds).

1. **Congruence Closure (`cc`)**: Closes the reflexive-symmetric-transitive-congruent hull of local `Id` assumptions in $O(n \log n)$ and emits an explicit `transitivity`/`symmetry`/`cong` proof term!
2. **`simp` (Term Rewriting with `@[simp]` Lemmas)**:
   - Maintains an indexed set of oriented `Id` lemmas (`additionZeroRight`, `mapAppend`, etc.).
   - Repeatedly rewrites the goal/hypotheses, emitting explicit `transport` / `J` chains so `Core.Check` verifies every rewrite step!
3. **`omega` (Presburger Linear Arithmetic Solver)**:
   - Solves linear inequalities and equalities over `Nat` and `Int` (`x + y = y + x`, `i < n` and `n <= m` implies `i < m`).
   - **Critical TCB Choice**:
     - *Proof-producing `omega`* (like Lean 4's `omega` tactic, emitting small reflection certificates checked by `Core.Check`): keeps TCB tiny (`Medium–High` cost).
     - *Oracle `omega`* (F\*/Dafny SMT style, trusting the solver without proof terms): simpler to implement (`Medium` cost), **but permanently puts the solver inside the TCB**.

### Level 3: Metaprogramming / Elaborator Reflection *(Idris 2 / Lean 4 `Elab`)*

Expose a quoted AST / `Core` reflection API + `Elab` monad so Ambiguos users can write:
- Custom `derive` generators (JSON codecs, lenses, `Show`, `DecEq`).
- Domain-specific tactics (`ring`, `finCases`, protocol state solvers).
- Custom `do`-style DSLs and compile-time checked format strings.

- **Prerequisite**: Must have **Level 1 (`Core.Check`)** first! Without an independent core checker, user-supplied `Elab` scripts could construct ill-typed `AST.Expression` values and break soundness.
- **Cost**: `High`.

### Automation Ladder Summary

| Level | Mechanism | TCB Impact (with `Core.Check`) | Solves | Cost |
| :---: | :--- | :--- | :--- | :--- |
| **0** | Equational reasoning library (`==<`, `>==`, `qed`) | Zero | Readable manual proofs | `Low` |
| **1** | NbE reflection (`byDecide`) | Zero (kernel checks `Refl`/`Yes`) | Concrete ground facts & finite search | `Low–Med` |
| **2a** | `cc` + `simp` rewriting | Zero (emits `J`/`transport` chains) | Inductive/algebraic boilerplate | `Med–High` |
| **2b** | `omega` (Presburger arithmetic) | Zero if proof-producing; High if oracle | `Nat`/`Int` index arithmetic & bounds | `Med–High` |
| **3** | `Elab` reflection / user macros | Zero (kernel validates output) | Custom `deriving`, domain tactics | `High` |

---

## 3. Modern Tooling & Concrete Syntax Tree (CST)

### Trivia-Preserving CST

Today, [README.md](../../README.md#L64) explicitly notes a painful limitation:
> `ambiguos format <file.amb>`: Parse and print formatted source to `stdout` (respecting declared operator fixities; comments are not preserved in the AST).

Because [Lexer.hs](../../src/Lexer.hs) skips whitespace/comments and [Parser/](../../src/Parser.hs) goes straight to `AST.Statement`, **comments and blank lines are destroyed** on format—and any future IDE `:split` code action cannot cleanly edit a file in place without ruining formatting.

**Design**:
- **Lossless CST (Rowan / Tree-sitter / `ghc-exactprint` style)**:
  - Every token in `Lexer.hs` attaches leading/trailing `Trivia` (spaces, newlines, `-- line comments`, `{- block comments -}`), or parses into a green/red syntax tree where concatenating all leaf tokens reproduces the **byte-for-byte original file**.
  - `ambiguos format` operates on the CST, preserving `-- |` doc comments, inline comments, and up to 1 intentional blank line.
  - Desugaring lowers `CST -> AST` with exact `SourceSpan`s.
- **Cost**: `Medium` (touches `Lexer.hs`, `Parser/*`, and `Pretty.hs`, leaving `TypeChecker` and `Evaluation` untouched!).

### Incremental Language Server Protocol (LSP)

Ambiguos already has half the hard semantic machinery needed for a great IDE experience:
- Structured `TypeDiagnostic`s with `SourceSpan`, `elabTrace`, and named metavariables ([Types.hs](../../src/TypeChecker/Types.hs#L125-L130)).
- Rich `Goal` snapshots (`goalExpected`, `goalLocals`, `goalRefinements`, `goalConstraints` in [Types.hs#L64-L72](../../src/TypeChecker/Types.hs#L64-L72)).
- Dependent `:split` code generation ([CaseSplit.hs](../../src/TypeChecker/CaseSplit.hs#L39-L73)).
- Glued NbE (`VGlued`) keeping folded definitions readable in inferred types.

**Key LSP Architecture Pieces**:

1. **Fault-Tolerant Parsing & Partial Elaboration**:
   - Currently a single parse error aborts the whole file (`ModuleParseError`), and a failed declaration stops typechecking.
   - An LSP needs synchronization points (top-level layout indentation boundaries) so a broken function doesn't kill hover/goals/completion in the rest of the file.
2. **Interactive Goal / InfoView Panel** *(Lean 4 / Agda-mode UX)*:
   - Putting the cursor on `?hole` (or inside an incomplete expression) queries the LSP custom notification (`$/ambiguos/goals`) and displays expected type, refined locals, and active `Ord`/`Eq` constraints live.
3. **One-Click Code Actions (`textDocument/codeAction`)**:
   - Clicking a hole `?goal` with variable `xs :: Vec (Succ n) a` in scope triggers `caseSplitGoal` and inserts `case xs of { VCons x xs1 -> ? }` at the cursor's indentation!
   - "Insert missing type signature" using Ambiguos's constraint-generalized inferred type.
   - "Fill hole with `Refl`" when `lhs` and `rhs` are already definitionally equal!
4. **Hover (`textDocument/hover`) with Glued Folding**:
   - Displays `Pretty`-printed types using `VGlued` so hovering on `vappend` shows `Vec (addition n m) a` instead of expanded recursion.
5. **Module-Level Incremental Caching**:
   - Cache checked `Context` per file content hash (plus transitive import hashes) so editing `Main.amb` doesn't re-verify `prelude.amb` on every keystroke.
6. **Documentation Generator (`ambiguos doc`)**:
   - Requires the CST (`-- |` doc comments attached to declarations) + `Context` signatures, emitting cross-linked Markdown or static HTML with clickable type links.

- **Cost**: `Medium–High` (LSP protocol + incremental driver + fault-tolerant recovery; `CaseSplit` and `Goal` inspection already exist!).

---

## 4. Putting the Roadmap Together

If Ambiguos aims for **Hybrid A+D ("Lean-lite Verified Systems")** or **Hybrid B+D ("Minimalist Agda")**, the highest-leverage sequence across all four documents is:

1. **Foundation Hardening**: Separate `CoreTerm` + ~350-LOC `Core.Check` (`Medium`); explicitly settle Axiom K vs `--without-K` + generalize `Id`/`J`/`Abort` to universe polymorphism (`Medium`).
2. **Everyday Language Polish**: Flat UTF-8 `String` (`PrimType PTString`), `Array`, record punning & functional updates, module `private`/exports, and `deriving (Eq, Ord, Show, DecEq)` (`Medium`).
3. **Proof & Tooling Ergonomics**: Level 0 equational library (`Low`) → Level 1 `byDecide` reflection (`Low–Med`) → CST formatter & LSP InfoView/code-actions (`Med–High`).
4. **Systems Compilation & Verification**: QTT `0`-erasure (`Medium`) feeding the **LLVM + Perceus** backend, optionally followed by proof-producing `omega` + `simp` (`High`) and linear `1`-resources (`High`).
