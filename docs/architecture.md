# Architecture

```mermaid
flowchart LR
    Src["Source (.amb / REPL)"] --> Lex["Lexer + Offside Layout"]
    Lex --> Par["Parser + Pattern Compiler"]
    Par --> TC["Bidirectional Elaboration"]
    TC <--> NbE["Glued NbE Kernel"]
    TC --> Eval["Normaliser / IO Runner"]
    TC -- "lowered; every module" --> Core["Independent Core Checker"]
    TC --> Erase["Erasure + LIR lint"]
    Erase --> LCNF["ANF LCNF + Closure Conversion"]
    LCNF --> Opt["Bounded Optimization + Reachability"]
    Opt --> RC["Ownership + RC Verification"]
    RC --> LLVM["LLVM IR"]
    LLVM --> Native["clang + C99 Runtime"]
    Par --> Pretty["Fixity-Aware Formatter"]
```

A source file is parsed and elaborated. The result is then lowered into the Core
and checked a second time; [trusted-core.md](trusted-core.md) describes that step.
A program that passes can be interpreted or compiled.

## Variables

The elaborator identifies a variable by a number, never by its spelling, and two
variables that are visible at once never share one. Binders in source text get even
numbers, the elaborator takes odd numbers from a growing supply, and the binders of
stored or renamed terms are negative, so they cannot capture a variable in scope. The
Core has no names and counts binders instead.

## Evaluation

The elaborator uses normalisation by evaluation. Values are quoted back to syntax
in a single capture-avoiding pass over de Bruijn levels (`NLevel`). Glued values
(`VGlued`) remember the folded definition they came from, so types and diagnostics
show `addition x y` instead of its unfolding, and many comparisons finish without
unfolding. Weak-head evaluation (`evaluateWeakHeadNormalForm`) stops without
reducing under binders.

`byRun` uses a separate strict evaluator with a step budget. `ambiguos run` and the
REPL evaluate in an environment from which proofs and identity casts are erased.

## Native compilation

`ambiguos compile` loads the imports, rejects unsolved goals, and then:

1. erases proofs and types, giving LIR, and lints it;
2. lowers to LCNF, a representation in A-normal form;
3. lifts closures and prepares direct calls, tail calls and partial applications;
4. runs bounded optimisation: simplification, dictionary specialisation, inlining,
   case-of-case and dead-argument elimination;
5. keeps the declarations reachable from `main`;
6. infers ownership and borrowed parameters, inserts reference-count operations,
   and lints them separately;
7. emits deterministic LLVM 21-compatible IR and links it with `rts/amb_rts.c`.

The [`--emit-*` flags](cli.md#compile) stop at an intermediate stage, so each
boundary can be inspected.

### Runtime

The runtime is packaged C99. It uses tagged 64-bit values, with arbitrary-precision
integers beyond the small integer range, boxed floats and strings, constructors,
partial applications and suspended `IO`. Checked `reset` and `reuse` operations
recycle a constructor in place when it is not shared. Floats print as the same
shortest decimal text as in `run`, including signed zero, infinities, NaN and
subnormals.

Two environment variables help with debugging reuse: `AMB_RTS_FORCE_SHARE` disables
it, and `AMB_RTS_REPORT_REUSE` reports it.

## Module map

| Path | Responsibility |
| :--- | :--- |
| `src/Automata/` | Regular expression parser (`Parser.hs`), AST (`Types.hs`), Thompson NFA (`NFA.hs`), and subset-construction DFA compiler (`DFA.hs`). |
| `src/StandardPrelude.hs` | The text of the standard prelude as it was at build time, by which the checker recognises it. |
| `src/Lexer.hs`, `src/Layout.hs` | DFA-driven lexical scanner (`Token`, `SourcePos`) and Haskell-style offside layout pass (`insertLayout`). |
| `src/Parser.hs`, `src/Parser/` | Entry points (`parseProgram`, `parseExpression`), parser monad & fixity table (`Monad.hs`), expressions (`Expr.hs`), patterns (`Pattern.hs`), declarations (`Decl.hs`), sugar normalisation (`Normalize.hs`), and source-annotated errors (`Error.hs`). |
| `src/SourceResolution.hs` | Gives every bound variable a number of its own, in ranges that never meet: even for a source text, odd for the elaborator, negative for stored and renamed terms. |
| `src/FloatLiteral.hs`, `src/LiteralSemantics.hs` | The float literal, equal by its bits, and the rules that all evaluators share for literal patterns, characters and large integers. |
| `src/PatternMatch.hs` | Compiles multi-equation clauses, nested patterns, guards, and `where` blocks into core `Lambda`/`Case` trees. |
| `src/TypeChecker.hs`, `src/TypeChecker/` | Bidirectional checking/synthesis (`Elaboration.hs`), metavariable store (`Meta.hs`), universe constraint solver (`Universe.hs`), higher-order/index unification & deferred instance resolution (`Unify.hs`), operator elaboration (`Operators.hs`), exhaustiveness & positivity checks (`PatternCheck.hs`), interactive `:split` (`CaseSplit.hs`), mutual groups (`Mutual.hs`), size-change termination (`Termination.hs`, over `RecursiveFields.hs`, `RecursiveCalls.hs` and `SizeChange.hs`), diagnostics (`Diagnostics.hs`), `deriving` clauses (`Deriving.hs`), proof erasure for runs (`ProofErasure.hs`, `RunEnvironment.hs`), and declaration checkers (`Declarations/`). |
| `src/Evaluation.hs`, `src/Evaluation/` | Semantic domain (`Value.hs`), primitive evaluators & `IO` runner (`Primitive.hs`), evaluator (`Eval.hs`), single-pass de Bruijn level quotation (`Quote.hs`), the analysis of a block of local definitions (`LocalBlock.hs`), the sort of a type given as a value (`TypeSort.hs`), definitional equality (`Equality.hs`), and the strict evaluator behind `byRun` (`Strict.hs`). |
| `src/Substitution.hs`, `src/Substitution/` | Free variable analysis (`FreeVariables.hs`), capture-avoiding substitution (`Substitute.hs`), and alpha-equivalence (`AlphaEquivalence.hs`). |
| `src/Core/` | Independent explicit Core syntax, bidirectional checker, data/namespace/positivity validation, dependent case checking, normalization helpers, the untrusted surface-to-Core adapter, and the gate that runs it on every module (`Gate.hs`). |
| `src/Compiler/` | Erasure to executable LIR; LIR/LCNF syntax, evaluators and linters; ANF lowering, closure conversion, calling conventions, bounded optimization, reachability, ownership/RC insertion and linting, LLVM emission, and compiler-driver orchestration. |
| `rts/` | Packaged C99 native launcher/runtime: tagged values, constructors, PAP application, BigInt/float/string primitives, IO, reference counting, and reset/reuse support. |
| `src/AST.hs`, `src/Diagnostics.hs`, `src/Pretty.hs`, `src/Module.hs` | Surface AST, source spans, fixity-aware pretty-printer/formatter, and transitive module loader (`qualified`, `as`, selective, `hiding`). |
| `app/Main.hs`, `app/Repl/` | CLI entrypoint (`check`, `compile`, `format`, `run`, REPL) and interactive Haskeline shell (`Commands.hs`, `Completion.hs`, `Display.hs`, `Input.hs`, `Load.hs`, `State.hs`, `Statement.hs`). |
