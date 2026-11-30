# 02 — `LCNF` IR, Join Points & Middle-End Optimisation Pipeline

## 1. Design of `LCNF` (ANF + Join Points)

`LCNF` (Lambda Compiler Normal Form, inspired by Lean 4's LCNF and GHC's Core-with-Join-Points) sits between `LIR` and Perceus/LLVM codegen. Every non-trivial subexpression is bound to a named SSA variable (`let x = rhs in body`), every call/constructor/primitive takes **atomic arguments** only, and local control flow uses **first-class join points** instead of heap-allocated closures.

### 1.1 Representation & Core Data Types (`src/Compiler/LCNF.hs`)

```haskell
module Compiler.LCNF where

newtype VarId  = VarId  { unVarId  :: Int } deriving (Eq, Ord, Show)
newtype JoinId = JoinId { unJoinId :: Int } deriving (Eq, Ord, Show)

-- | Runtime representation classification (all RBoxed in M2-M6; unboxed in M7).
data Rep
    = RBoxed          -- 64-bit tagged AmbVal (fixnum, immediate scalar, or ptr to AmbObj)
    | RI64            -- Unboxed 64-bit signed integer (M7 worker/wrapper)
    | RF64            -- Unboxed IEEE 754 double (M7 worker/wrapper)
    | RChar           -- Unboxed 32-bit Unicode scalar (M7 worker/wrapper)
    | RErased         -- Zero-bit erased proof / type / world token
    deriving (Eq, Ord, Show)

data Param = Param
    { paramId       :: !VarId
    , paramRep      :: !Rep
    , paramBorrowed :: !Bool          -- Populated by Perceus Borrow Inference (M5)
    } deriving (Eq, Show)

-- | Atomic arguments (zero computation, safe to duplicate or reorder).
data Arg
    = AVar !VarId
    | ALit !Literal
    | AErased
    deriving (Eq, Show)

data CtorTag = CtorTag
    { ctorIndex    :: !Int            -- 0-based index in DataInfo.dataConstructors
    , ctorName     :: !Identifier
    , ctorArity    :: !Int            -- Runtime field count
    , ctorIsEnum   :: !Bool           -- True when all constructors in DataInfo have arity 0
    } deriving (Eq, Ord, Show)

-- | Right-hand side of a non-recursive SSA let-binding.
data LetVal
    = LValArg !Arg
    | LValApp !VarId ![Arg]           -- Unknown / closure / PAP call
    | LValDirect !Identifier ![Arg]   -- Saturated call to known top-level @fn_fast (M3+)
    | LValPap !Identifier ![Arg]      -- Under-saturated PAP allocation (M3+)
    | LValClosure ![Param] !Code      -- Pre-M3 local lambda (eliminated in M3 ClosureConvert)
    | LValCtor !CtorTag ![Arg]        -- Saturated constructor allocation
    | LValProj !Int !VarId            -- Field projection from scrutinized ctor (0-based)
    | LValPrim !LPrimOp ![Arg]        -- Saturated primitive op
    -- Inserted in M5 (Perceus):
    | LValReset !VarId                -- Conditional dealloc returning reuse token or NULL
    | LValReuse !VarId !CtorTag ![Arg]-- Allocate ctor reusing non-NULL token
    deriving (Eq, Show)

data Alt
    = AltCtor !CtorTag ![VarId] !Code -- Constructor tag match; fields bound or projected
    | AltLit !Literal !Code
    | AltDefault !Code
    deriving (Eq, Show)

-- | ANF control-flow expressions.
data Code
    = CLet !Param !LetVal !Code
    | CJoin !JoinId ![Param] !Code !Code  -- Join point: jp j(xs) = rhs in body
    | CJump !JoinId ![Arg]                -- Tail-only jump to enclosing join point
    | CCase !VarId ![Alt]
    | CReturn !Arg
    | CTailCall !Identifier ![Arg]        -- Self or mutual tail call (for M3 musttail/loop)
    | CUnreachable
    deriving (Eq, Show)

data FunDecl = FunDecl
    { funName      :: !Identifier
    , funParams    :: ![Param]
    , funRetRep    :: !Rep
    , funBody      :: !Code
    , funIsGlobal  :: !Bool           -- True for 0-arity CAF / top-level value
    , funInline    :: !InlineHint     -- Never | Always | Small | LoopBreaker
    , funDictArity :: !Int            -- Number of leading Instance dictionary params (M7)
    } deriving (Eq, Show)
```

### 1.2 Explicit Constructor Tag Assignment

In `LCNF/Lower.hs`, constructor tags are assigned deterministically from `DataInfo.dataConstructors` (in declaration order, `0, 1, 2, ...`). Standard `prelude.amb` types get exact canonical tags:
- `Unit`: `Unit = 0` (arity 0, immediate)
- `Bool`: `False = 0`, `True = 1` (arity 0, immediate)
- `Ordering`: `LT = 0`, `EQ = 1`, `GT = 2` (arity 0, immediate)
- `Nat`: `Zero = 0` (arity 0), `Succ = 1` (arity 1)
- `Maybe`: `Nothing = 0` (arity 0), `Just = 1` (arity 1)
- `Either`: `Left = 0` (arity 1), `Right = 1` (arity 1)
- `Pair`: `Pair = 0` (arity 2)
- `List`: `[] = 0` (arity 0), `(:) = 1` (arity 2)

Nullary constructors (`ctorArity == 0`) have **zero heap allocation** — they lower to immediate 64-bit tagged constants (`03-memory-perceus-and-rts.md`).

### 1.3 First-Class Join Points

A join point `CJoin j [x1..xn] rhs body` represents a **continuation** that may be invoked **only in tail position** inside `body` (never captured in a closure, stored in a constructor, or called non-tail).
Why join points are indispensable:
1. **Guard fallthrough** (`DesugarCase.hs`): Failed `BoolGuard` / `PatGuard` branches jump to a shared fallback join point `j_fail()` instead of duplicating the remaining decision tree.
2. **Case-of-Case without exponential blowup**: When pushing an outer `Case` into a multi-branch inner `Case`, the outer continuation becomes `CJoin j_k [r] outer_alts (inner_case ...)` and each inner branch simply ends with `CJump j_k [res]`.
3. **Zero-allocation LLVM lowering**: Every `CJoin` becomes a labelled LLVM basic block, and every `CJump j [a1..an]` becomes a direct `br label %j` feeding an LLVM `phi` node — zero closures, zero heap traffic, and zero register spills!

### 1.4 `lintLCNF` Invariants
`lintLCNF` runs automatically after `Lower` and after **every** middle-end pass in tests/debug builds:
1. **SSA uniqueness**: Every `VarId` and `JoinId` is bound at most once in a `FunDecl`.
2. **ANF atomicity**: Every argument in `LetVal`, `CJump`, `CReturn`, `CTailCall` is an `Arg`, never a nested expression.
3. **Join-point tail discipline**:
   - `CJump j args` only appears in tail position of `body` (never inside `LetVal` or `LValClosure`!).
   - `j` is in scope and `length args == length params`.
   - A `CJoin` in `body` does not jump out across a `LValClosure` boundary (`LValClosure` introduces a fresh join-scope barrier).
4. **Effect safety**: Effectful primitives (`LPrimIO _`) are never dropped or bound under unused variables without executing when world-token applied.
5. **Post-M3 closedness**: After `ClosureConvert`, zero `LValClosure` nodes remain anywhere in the module.

---

## 2. Middle-End Pass Ordering

```mermaid
flowchart LR
    LIR["LIR (M1)"] --> LOW["Lower to LCNF (M2)"]
    LOW --> SIMP1["Simplify (M6)"]
    SIMP1 --> COC["CaseOfCase (M6)"]
    COC --> SPEC["Specialize (M7)"]
    SPEC --> WW["WorkerWrapper (M7)"]
    WW --> SIMP2["Simplify Final (M6)"]
    SIMP2 --> CC["ClosureConvert + Fast/Slow + Loopify (M3)"]
    CC --> PER["Perceus RC + Borrow + Reset/Reuse (M5)"]
    PER --> LLVM["LLVM 21 .ll Codegen (M4)"]
```

*(Note: During incremental development, `M2 -> M3 -> M4 -> M5` runs cleanly with `Simplify`/`CaseOfCase`/`Specialize`/`WorkerWrapper` disabled as no-op identity passes until `M6` and `M7` plug them in before `ClosureConvert`!)*

---

## 3. Pass Specifications

### Pass 1 — `Simplify` (`src/Compiler/LCNF/Simplify.hs`, M6)

Iterated up to a bounded fixpoint (`maxRounds = 4` or zero AST changes):
1. **Occurrence Analysis**: Counts occurrences of each `VarId` and `JoinId` (`Dead | OnceTail | OnceNonTail | Many`), and detects mutually recursive SCCs (`Tarjan SCC`) marking one function per cycle as `LoopBreaker` (`funInline = LoopBreaker`) so the inliner can **never** diverge on `isEvenNat`/`isOddNat` or `treeSize`/`forestSize`.
2. **Beta / Known-Call Inlining**:
   - Inlines `FunDecl` calls (`LValDirect`) when `funInline == Always`, or `OnceNonTail` in the module, or AST node size $\le 25$ nodes (provided `funInline /= LoopBreaker`), substituting arguments and freshening `VarId`s.
   - Inlines local `LValClosure` calls immediately (`(\x -> body) y ~> let x = y in body`).
   - Inlines `OnceTail`-used join points (`CJoin j ps rhs (CJump j args)` $\leadsto$ `let ps = args in rhs`).
3. **Dead Code & Dead Argument Elimination (DCE / DAE)**:
   - Drops unused `CLet p rhs body` whenever `rhs` is pure (not `LPrimIO _`, not unknown recursive call unless proven terminating/pure; note non-partial Ambiguos functions are termination-checked, while `partial` definitions in `TypeChecker` may diverge and are kept unless pure).
   - Drops unused `CJoin` bindings and dead parameters from `CJoin` / internal non-exported `FunDecl`s.
4. **Let-Floating & Case-of-Known-Constructor**:
   - `let x = (let y = e1 in e2) in e3` $\leadsto$ `let y = e1 in let x = e2 in e3` (including `CJoin` normalization).
   - `case (Ctor k args) of { ... Ctor k vs -> rhs ... }` $\leadsto$ `let vs = args in rhs`.
   - `case (Lit l) of { ... Lit l -> rhs ... }` $\leadsto$ `rhs`.
   - `case x of { Ctor k vs -> Ctor k vs; ... }` (identity-reconstruction) $\leadsto$ `CReturn (AVar x)`!
5. **Constant Folding & Algebraic Identities on `PrimOp`s**:
   - Folds closed literal applications (`IntAdd 2 3 ~> 5`, `IntEq 2 2 ~> True`, `StringAppend "a" "b" ~> "ab"`, etc., using the exact total semantics of `01-erasure-and-lir.md`).
   - Algebraic identities: `x + 0 ~> x`, `x * 1 ~> x`, `x * 0 ~> 0`, `IntNeg (IntNeg x) ~> x`, `BoolEq x True ~> x`.

### Pass 2 — `CaseOfCase` (`src/Compiler/LCNF/CaseOfCase.hs`, M6)

Eliminates intermediate `Maybe`/`Either`/`Bool`/`Pair` heap allocations across composed functions (e.g., `case head xs of { Nothing -> ...; Just y -> ... }`, `ordLt (boolCompare x y)` in `prelude.amb:237`!).

**Transformation Rule**:
Given an outer `Case` scrutinizing `r` bound by an inner `Case` (or nested `CLet`/`CJoin` ending in `CCase`):
```text
let r = case s of { A -> e1; B -> e2 }
in case r of { Nothing -> k0; Just v -> k1 }
```
Rewrite using a single shared join point `j_out`:
```text
jp j_out(r) =
  case r of
    Nothing -> k0
    Just v  -> k1
in case s of
     A -> let r1 = e1 in jump j_out(r1)
     B -> let r2 = e2 in jump j_out(r2)
```
Then `Simplify` immediately inlines `j_out` at known-constructor leaves (`e1 = Nothing`, `e2 = Just y`) without duplicating `k0`/`k1` across branches that don't construct a known tag!
- Guardrail: Only apply when outer `alts` size $\le 40$ nodes or at least one inner leaf is a known constructor/literal.

### Pass 3 — `Specialize` (`src/Compiler/LCNF/Specialize.hs`, M7)

Ambiguos heavily uses type-class dictionaries (`Eq`, `Ord`, `Add`, `Semigroup`, `Monoid`, `Functor`, `Monad`, `Shape` in `prelude.amb` and `Regressions.hs`) and constrained instances (`instance Eq a => Eq (List a)`, `instance (Eq a, Eq b) => Eq (Pair a b)`).

Without specialization, `x == y` in `allEq` or `listEq` allocates/passes dictionary records and performs indirect function-pointer calls on every element!

**Algorithm**:
1. **Dictionary Identification**:
   - Every `FunDecl` records `funDictArity` (or marks parameters whose elaborated type head is a class record in `contextRecords` where `dictVisibility == Instance`).
   - Every `InstanceDeclaration` produces a known top-level dictionary constructor application `LValCtor dictCtor [superDicts..., methodClosures...]`, and superclass projections (`_super_Ord_0_Eq`) are `LValProj 0 dict`.
2. **Call-Site Specialization**:
   - Whenever `LValDirect fn args` (or `LValApp`) supplies **known dictionary arguments** (either a top-level `instance_Eq_Int` global or a `LValCtor` built from known dictionaries, e.g., `instance_Eq_List instance_Eq_Int`) to a polymorphic function `fn`:
   - Compute a canonical specialization key `(fn, [dictShape_0, ...])`.
   - If `(fn, shape)` is already in the `SpecCache`, rewrite the call directly to `LValDirect spec_fn remainingArgs`.
   - Otherwise, clone `fn`, substitute the known dictionary parameters with their concrete `LValCtor` / `LValProj` method bindings, run `Simplify` on the clone (which collapses `LValProj 0 dict` $\leadsto$ `primIntEq`!), and register `spec_fn`.
3. **Polymorphic Recursion Termination Guard**:
   - Bound specialization per original function by `maxSpecDepth = 4` and `maxClonesPerFn = 16`. If a recursive call grows dictionary nesting depth (`Eq (Box (Box ...))`) past `maxSpecDepth`, fall back to the unspecialized dictionary call.

### Pass 4 — `WorkerWrapper` & Scalar Unboxing (`src/Compiler/LCNF/WorkerWrapper.hs`, M7)

After `Specialize` resolves polymorphic functions to concrete `Int`, `Float`, `Char`, `Bool`, or flat `Pair`/`Record` types:
1. **Scalar Unboxing**:
   - Functions taking/returning `Int` (`RI64`), `Float` (`RF64`), or `Char` (`RChar`) are split into:
     - **Worker** `$wfn` operating directly on unboxed `i64` / `double` / `i32` LLVM registers (`fastcc`), avoiding fixnum tag/untag shifts (`<< 1 | 1`, `>> 1`) and `AMB_KIND_FLOAT` heap boxing inside tight loops!
     - *(Careful: Because Ambiguos `Int` promotes to `BigInt` on 63-bit overflow, `RI64` worker unboxing uses either full `i64` with explicit overflow fallback OR tagged `i64` when `WorkerWrapper` keeps `amb_add` checked — wait: let's be crisp! `RF64` (`double`) and `RChar` (`i32`) NEVER overflow, so they unbox 100% unconditionally to LLVM `double` and `i32`! For `Int`, `$wfn` unboxes `i64` tagged-or-raw in `[-2^62, 2^62-1]` ONLY when arithmetic stays unboxed with an inline overflow cold-path trap/promote, OR uses unboxed `double`/`i32` + `Constructed Product Result (CPR)` for flat `Pair`/`Point` returns!)*
   - **Constructed Product Result (CPR)**: Functions returning a freshly constructed single-constructor record/tuple (`Pair a b`, `MkPoint x y`) split into a worker returning LLVM multiple-value `{ ptr, ptr }` (or `{ i64, i64 }`) in registers and a tiny wrapper allocating `Pair` only if needed — eliminating intermediate tuple heap allocations!
   - **Closed `Nat` Optimization**: Closed `Nat` functions without `Nat` values escaping into polymorphic containers (`addition`, `natEq`, `natCompare`) can optionally use `RI64` counter representation (`Zero = 0`, `Succ n = n + 1`) when `NatToInt` or closed `Nat` arithmetic dominates.
2. **Wrapper**: A thin `fn` wrapper unboxes arguments, calls `$wfn`, and re-boxes the result for higher-order/slow-entry callers, marked `funInline = Always` so direct callers fuse away the wrapper completely.

### Pass 5 — `ClosureConvert` & Fast/Slow Arity Split (`src/Compiler/LCNF/ClosureConvert.hs`, M3)

1. **Lambda Lifting**:
   - Every `LValClosure params rhs` inside `FunDecl` has its free variables `fv1..fvk` computed.
   - Hoist to a new top-level `FunDecl` `fn_lam_i(fv1..fvk, params...) = rhs`.
   - Replace the local `LValClosure` with:
     - `LValPap fn_lam_i [fv1..fvk]` (if `k > 0` or `length params > 0`, allocating a closure/PAP object capturing `fv1..fvk` with missing arity `length params`), or
     - `LValDirect fn_lam_i []` if 0-arity constant.
2. **Dual Calling Convention (`@fn_fast` & `@fn_clos`)**:
   - Every top-level function `fn` of runtime arity $N \ge 1$ gets:
     - **Fast entrypoint** `@fn_fast(p1, ..., pn)`: direct `fastcc` LLVM function called by all saturated `LValDirect` and `CTailCall` sites — zero PAP allocation, zero arity checks!
     - **Slow / Closure entrypoint** `@fn_clos(ptr %pap, ptr %arg)` (or generic `amb_apply_n` table dispatcher): invoked by `LValApp` when the callee is an unknown higher-order closure/PAP, accumulating arguments in `AmbPap` until `pap->missing == 0`, then unpacking captured args + new arg into a tail call to `@fn_fast`!
3. **Tail-Call Loopification**:
   - Self-recursive `CTailCall fn args` in `@fn_fast` lowers directly to a `CJump loop_hdr args` inside `@fn_fast` (an LLVM `br label %loop_hdr` + `phi` loop!), guaranteeing $O(1)$ stack space even if LLVM `clang -O2` encounters complex RC cleanup around other calls.
   - Mutual tail calls (`isEvenNat` / `isOddNat`) emit `musttail call fastcc` in LLVM (`03-memory-perceus-and-rts.md`).

---

## 4. Worked Optimisation Traces

### Trace A — Type-Class Specialization (`allEq 1 2` in `Regressions.hs`)
**Before `Specialize` (M2)**:
```text
@allEq (d_Eq :: RBoxed) (x :: RBoxed) (y :: RBoxed) : RBoxed =
  let eq_fn = proj 0 d_Eq          -- field 0 of Eq dictionary is (==)
  in app eq_fn x y                 -- indirect closure call!

@main_expr () =
  let d = global instance_Eq_Int
  in direct @allEq [d, 1, 2]
```
**After `Specialize` + `Simplify` (M6–M7)**:
```text
@allEq_Eq_Int (x :: RBoxed) (y :: RBoxed) : RBoxed =
  prim IntEq x y                   -- `proj 0 instance_Eq_Int` folded to `primIntEq`!

@main_expr () =
  direct @allEq_Eq_Int [1, 2]      -- Inlined + constant-folded to `False` (tag 0)!
```

### Trace B — `CaseOfCase` + Join Point (`ordLt (boolCompare x y)`)
**Before `CaseOfCase`**:
```text
let r = case x of
          False -> case y of { False -> EQ ; True -> LT }
          True  -> case y of { False -> GT ; True -> EQ }
in case r of
     LT -> True
     EQ -> False
     GT -> False
```
**After `CaseOfCase` + `Simplify`**:
```text
jp j_out(r) = case r of { LT -> True ; EQ -> False ; GT -> False }
in case x of
     False -> case y of { False -> False ; True -> True }   -- EQ/LT folded away!
     True  -> case y of { False -> False ; True -> False }  -- zero Ordering allocation!
```

### Trace C — Self-Tail-Call Loopification (`foldl`)
**Source (`prelude.amb:399-401`)**:
```haskell
foldl f z [] = z
foldl f z (x : xs) = foldl f (f z x) xs
```
**After `ClosureConvert` (M3)**:
```text
@foldl_fast (f :: RBoxed) (z :: RBoxed) (xs :: RBoxed) : RBoxed =
  jp loop(z_acc, xs_cur) =
    case xs_cur of
      Ctor 0 []        -> return z_acc
      Ctor 1 [x, rest] ->
        let z_next = app f [z_acc, x]
        in jump loop(z_next, rest)
  in jump loop(z, xs)
```
In LLVM 21 (`M4`), `jp loop` becomes a basic block with two `phi` nodes (`%z_acc`, `%xs_cur`) and runs in **constant stack space** for $N = 10^6$ elements!
