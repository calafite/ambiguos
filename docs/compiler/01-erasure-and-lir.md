# 01 — Type/Proof Erasure, Semantic Corner Cases & `LIR`

## 1. Why `Visibility` Alone Is Unsound for Erasure

In `src/AST.hs`, binders carry `Visibility = Explicit | Implicit | Instance`. A naive compiler that erases `Implicit` and `Instance` arguments while keeping `Explicit` arguments fails in **both directions** on Ambiguos:

| Example in Ambiguos | Visibility | Actual Role | Correct Erasure |
| :--- | :--- | :--- | :--- |
| `polyIdentity :: (a :: Type) -> a -> a` (`Regressions.hs`) | `Explicit` | Type parameter `a :: Type` | **ERASE** (`a` has sort `Universe`) |
| `cong :: (f :: a -> b) -> Id a x y -> ...` (`prelude.amb`) | `Explicit` | Proof `Id a x y` | **ERASE** (type reduces to `Identity`) |
| `allEq :: {{Eq a}} -> a -> a -> Bool` (`prelude.amb`) | `Instance` | Type-class dictionary record | **KEEP** (runtime method table) |
| `vecLen :: {n :: Nat} -> Vec n a -> Nat` | `Implicit` | Computational natural number | **KEEP** (`Nat` is a runtime `Type` data value) |
| `VCons :: {k :: Nat} -> a -> Vec k a -> Vec (Succ k) a` | `Implicit` | Constructor index witness | **See §2.2** (never bound by `PatCon`) |

Therefore, erasure **must be driven by `contextTypes` (and `contextData`) using a Letouzey / Brady arity-sort criterion**, never by syntactic `Visibility`.

---

## 2. Formal Erasure Classification

### 2.1 Sort & Proof Erasability Judgement (`classifyType`)

Given the elaboration `Context`, define a four-way classification for any type expression `T`:

```haskell
data Erasability
    = Computational   -- Runtime-relevant value (Int, Bool, List a, Eq a dict, Nat -> Nat, IO a)
    | ErasedType      -- Type or type constructor: reduces after peeling Pis to `Universe _`
    | ErasedProof     -- Identity proof: reduces after peeling Pis to `Identity _ _ _`
    | ErasedEmpty     -- Uninhabited proof: reduces after peeling Pis to `VoidType`
    deriving (Eq, Show)
```

To compute `classifyType :: Context -> Expression -> Erasability`:
1. Evaluate `T` to weak-head normal form via `weakHeadNormalType ctx T`.
2. Peel leading `Pi _ x dom codom` binders recursively, extending `ctx` with `(x, dom)` (using `extendContextType`) until reaching a non-`Pi` head `H`:
   - Notice **contravariance is irrelevant for arity**: `(a :: Type) -> Type` peels to `Universe _`, so it is `ErasedType`; `(x :: Nat) -> Id Nat x x` peels to `Identity ...`, so it is `ErasedProof`; `(x :: Nat) -> Nat` peels to `Nat`, so it is `Computational`!
3. Inspect the head `H` (after `unfoldApp H`):
   - `Universe _` → `ErasedType`
   - `Identity` (with 3 args, i.e., `Id A x y`) → `ErasedProof`
   - `VoidType` → `ErasedEmpty`
   - `Variable d` where `d` is a `DataInfo` with `dataConstructors == []` (and not a primitive) → `ErasedEmpty`
   - Otherwise (`PrimType _`, `Variable _` with $\ge 1$ constructors, `MetaVar _` if any remained, neutral variable `a :: Type`) → `Computational`.

**Subtlety — Polymorphic Variables `x :: a` where `a :: Type`**:
When a function has type `(a :: Type) -> a -> a`:
- Binder 1 has domain `Type` (`Universe _`) → `classifyType` returns `ErasedType` → parameter `a` is erased!
- Binder 2 has domain `Variable "a"`. Since `a` has type `Type` (it is a small type, NOT a `Universe`), `classifyType ctx (Variable "a")` returns `Computational` → parameter `x` is **kept**!
- What if a function takes a higher-ranked proof `(p :: (x :: Nat) -> Id Nat x x)`? `classifyType` peels `(x :: Nat)` and sees `Identity`, returning `ErasedProof` → parameter `p` is erased!

**Erased Marker `□` (`LUnitErased`)**:
Rather than dropping erased binders unevenly and risking arity confusion in higher-order applications, we distinguish:
- **Zero-argument / erased terms**: Any expression whose *synthesized/expected type* is `ErasedType`, `ErasedProof`, or `ErasedEmpty` lowers to the singleton erased token `LUnitErased` (`□`).
- **Binder elimination**: Whenever a `Lambda` binds a parameter `p` whose domain `dom` satisfies `classifyType ctx dom /= Computational`, we eliminate the binder (if `p` still appears in erasable sub-positions, those sub-positions have already turned into `LUnitErased`; the `Lambda` wrapper itself is dropped, and the matching `Application` drops the argument!).
- **Top-level erased constants** (e.g., `type Endo a = a -> a`, `symUse :: Id Nat Zero Zero`): omitted from runtime code emission altogether (or kept only as `LUnitErased` if referenced in a residual position).

### 2.2 Constructor Fields vs Function Binders

Reading `src/TypeChecker/Declarations/Data.hs` (`usedParamsFor`, lines 103–112) and `src/Evaluation/Eval.hs` (`tryMatch`, lines 169–175) reveals a critical Ambiguos invariant:
- `DataInfo` stores `dataParams`, `dataIndices`, and `dataConstructors :: [(Identifier, Expression)]`.
- In `contextTypes`, a constructor `C` has `fullConType` with `Implicit` binders prepended for used `dataParams` (e.g. `Cons :: {a :: Type} -> a -> List a -> List a`, `VCons :: {a :: Type} -> {k :: Nat} -> a -> Vec k a -> Vec (Succ k) a`).
- In `Evaluation/Eval.hs`, `PatCon` pattern matching extracts **only `Explicit` arguments**:
  `let explicitArgs = [argument | (Explicit, argument) <- args]`.
  Implicit constructor binders like `{k :: Nat}` in `VCons` are **never** bound by `PatCon` in Ambiguos!

**Exact Constructor Erasure Rule**:
For any constructor `C` with `fullConType` in `contextTypes`:
- A constructor field binder `(vis, _, dom)` is **retained in the runtime heap object** if and only if:
  1. `vis == Explicit`, **AND**
  2. `classifyType ctx dom == Computational`.
- All `Implicit` constructor binders and all `Explicit` type/proof/void fields (e.g., `MkBox :: (a :: Type) -> a -> Box`) are erased at construction sites and omitted from `PatCon` field bindings!
- By contrast, for **functions** (`Lambda` and function `Application`), **all** `Computational` binders are kept regardless of `Visibility` (`Explicit`, `Implicit`, and `Instance`).

### 2.3 Identity, `J`, `Refl`, `Void`, and `Abort`

Ambiguos includes Martin-Löf identity (`Identity`, `Reflexivity`, `J`) and `VoidType`/`Abort` (`src/AST.hs:145-149`, `src/TypeChecker/Elaboration.hs:68-132`):

1. **`Identity A x y` & `Reflexivity A x`**:
   - Both inhabit `Universe _` or `Id A x y` (`ErasedType` / `ErasedProof`). Both erase directly to `LUnitErased`.
2. **`J A x P d y p`**:
   - Type of `J` (`Elaboration.hs:99-126`): `(A :: Type) -> (x :: A) -> (P :: (y :: A) -> Id A x y -> Type) -> (d :: P x (Refl A x)) -> (y :: A) -> (p :: Id A x y) -> P y p`.
   - Under `J`-elimination in closed/runtime code (where `p :: Id A x y` is canonical `Refl`), `evalJ` (`Eval.hs:258-262`) reduces `J A x P d y (Refl _ _) ~> d`.
   - Because `A`, `P`, and `p` are erasable (`ErasedType` / `ErasedProof`), and `x` and `y` are only indices of `p` (`J` never inspects `x` or `y` at runtime!), a saturated `J A x P d y p` erases **directly to `erase(d)`**!
   - If `J` appears partially applied (e.g.eta-unexpanded `J A x P`), eta-expand `J` to its 6 binders during lowering so `J A x P d y p ~> d` always fires. Consequently, `symmetry`, `transitivity`, `cong`, and `transport` in `prelude.amb:380-394` compile to zero-cost identity or trivial wrappers!
3. **`Refl` Pattern Matching**:
   - In `Eval.hs:165-168`, `PatCon "Refl" []` and `PatCon "Refl" [pA, px]` match `VRefl typeA x`.
   - Note `reflVal :: Id Int x y -> Int; reflVal prf = case prf of { Refl _ v -> v }` (`Regressions.hs:559-560`)!
   - **Critical catch!** Look closely at `Regressions.hs:559-560`!
     ```haskell
     reflVal :: Id Int x y -> Int
     reflVal prf = case prf of { Refl _ v -> v }
     ```
     Wait: in `reflVal`, `x` is in scope in the type (`Id Int x y`), and `Refl _ v` binds `v` to the `x` stored inside `VRefl typeA x`! If `Id Int x y` were unconditionally erased before checking whether `Refl [pA, px]` binds `px`, `v` would have no runtime value if `x` was an implicit `{x :: Int}` that got erased?!
     Let's check `x` in `reflVal :: Id Int x y -> Int`:
     In Ambiguos, `x` and `y` are generalized as **Implicit `{x :: Int} -> {y :: Int}`** (computational implicits, NOT `Universe`, so `classifyType` keeps `{x :: Int}` and `{y :: Int}`!). AND `Refl _ v` in `case prf` knows from `prf`'s type `Id A lhs rhs` that `px` equals `lhs`!
     - If `PatCon "Refl" []`: single branch with no bindings → drop the `Case` entirely and emit the branch RHS!
     - If `PatCon "Refl" [pA, px]`: from the scrutinee's elaborated type `Id tyA lhs rhs`, `pA` binds `LUnitErased` (if `tyA` is `Universe`) and `px` binds `erase(lhs)` (i.e., `let px = erase(lhs) in ...`) — no runtime inspection of `prf` needed at all, and `reflVal (Refl Int 9)` evaluates `lhs = 9` and returns `9`!
     - That keeps `Id` 100% erased at runtime while still making `reflVal` (`Regressions.hs:560`) work identically to `Eval.hs`!
4. **`VoidType` and `Abort A v`**:
   - `Void` has 0 constructors; any closed term of type `Void` is unreachable at runtime.
   - `Abort A v` lowers to `LUnreachable` (and empty `Case target []` lowers to `LUnreachable`).

---

## 3. `IO` Lowering: Suspended Semantics in a Strict Native Binary

In `Evaluation/Eval.hs:265-298`, `IO` actions are built as lazy data trees (`VPrimOp IOPure [_, x]`, `VPrimOp IOBind [_, _, ma, k]`, `VPrimOp IOPutStrLn [s]`, `VPrimOp IOGetLine []`) and only executed when `executeIO` interprets `main`.

If a native strict compiler executed `IOPutStrLn` eagerly when `putStrLn "a"` is constructed, the program:
```haskell
ignoreFirst :: IO Unit
ignoreFirst =
    let unused = putStrLn "SHOULD NOT PRINT"
     in putStrLn "ok"
```
or
```haskell
actions :: List (IO Unit)
actions = [putStrLn "a", putStrLn "b"]
```
would execute side effects out of order or execute dead `IO` expressions!

**Exact Solution — World-Token Thunking (`RealWorld# -> a`)**:
1. Every value of type `IO a` is represented at runtime as a **1-argument closure** taking an erased world token `(_w :: □)`.
2. The 7 `IO` `PrimOp`s lower as follows:
   - `IOPure {_a} x` $\leadsto$ `LLam _w (erase x)`
   - `IOBind {_a} {_b} ma k` $\leadsto$ `LLam _w (LLet tmp (LApp (erase ma) LUnitErased) (LApp (LApp (erase k) (LVar tmp)) LUnitErased))`
   - `IOPutStr s` $\leadsto$ `LLam _w (LPrim IO_PutStr [erase s, LVar _w])`
   - `IOPutStrLn s` $\leadsto$ `LLam _w (LPrim IO_PutStrLn [erase s, LVar _w])`
   - `IOGetLine` (arity 0 in `Primitive.hs:64`!) $\leadsto$ `LLam _w (LPrim IO_GetLine [LVar _w])`
   - `IOReadFile p` $\leadsto$ `LLam _w (LPrim IO_ReadFile [erase p, LVar _w])`
   - `IOWriteFile p c` $\leadsto$ `LLam _w (LPrim IO_WriteFile [erase p, erase c, LVar _w])`
3. Partial applications (e.g., `putStrLn` passed as `(String -> IO Unit)` to `map putStrLn lines`) work automatically because `putStrLn = \s -> \_w -> LPrim IO_PutStrLn [s, _w]` is simply a 2-argument curried function!
4. The native `main` wrapper calls `amb_apply1(amb_main_closure, AMB_ERASED_UNIT)` once at program startup.
5. In `LIR` and `LCNF`, `IO_*` primitives take `_w` as an explicit state argument and are flagged `OpEffectful` so middle-end CSE/DCE/let-floating never drops or reorders them once `_w` is applied.

---

## 4. Dual `String` / `List Char` & Total Primitive Semantics

### 4.1 `String` vs `List Char` (`Eval.hs` & `Primitive.hs`)
In `prelude.amb:26`, `type String = [Char]`, so `"abc"` has type `List Char` and can be passed to `length`, `map`, `(++)`, or `Case` with `[]`/`(:)` patterns (`Regressions.hs:171,405`).
- In `LIR`, `LitString Text` stays `LLit (LitString t)`.
- Pattern matching on `List` (`[]` / `(:)`) in `DesugarCase.hs` compiles uniformly to constructor tags (`0 = []`, `1 = (:)`), while `03-memory-perceus-and-rts.md` ensures `AmbString` uses `tag = 0` for `""` and `tag = 1` for non-empty strings so polymorphic `List` code handles `LitString` in $O(1)$ without breaking `length "abc" == 3`!

### 4.2 Total Primitive Edge Cases (All 54 `PrimOp`s in `src/AST.hs`)
Matching `src/Evaluation/Primitive.hs` exactly:
1. **Floored Division & Modulo**: `IntDiv` and `IntMod` use **floored** division (`div`/`mod` toward $-\infty$), **not** C/LLVM truncated `sdiv`/`srem` (`(-7) \`div\` 3 == -3`, `(-7) \`mod\` 3 == 2`).
2. **Total Boundary Cases (`Total` probes in `Regressions.hs:179-183`)**:
   - `IntDiv a 0` and `IntMod a 0`: return `0` (in `evalLIR` / `evalLCNF` / `amb_rts.c`; differential harness accepts `NbE` stuck `VPrimOp` on `Total` probes and treats total-sentinel equality consistently).
   - `IntPow a b` for `b < 0`: returns `0`.
   - `IntToChar n` for `n < 0 || n > 0x10FFFF`: returns `'\0'` (`U+0000`) instead of crashing `chr`.
   - `FloatToInt x` / `FloatTruncate x` for `isNaN x || isInfinite x`: returns `0`.
   - `StringIndex s i` for `i < 0 || i >= charLen s`: returns `Nothing` (`tag = 0`), else `Just (charAt s i)` (`tag = 1`).
   - `StringSlice s start`: drops `max 0 start` characters.
3. **`IntFold`**: `IntFold {_A} n z step` loops `i = 0 .. n-1` calling `step i acc` (`if n <= 0 then z`). In `LIR`, `IntFold` lowers directly to a local recursive tail loop `letrec loop i acc = if i >= n then acc else loop (i + 1) (step i acc) in loop 0 z`, unlocking full inlining and unboxing in `M6`–`M7`!

---

## 5. `CaseBranch` Desugaring (`src/Compiler/LIR/DesugarCase.hs`)

Elaborated `Case` expressions (`TypeChecker/PatternCheck.hs`) still retain:
- Nested constructor/tuple/list patterns (`PatCon`, `PatTuple`, `PatList`),
- `PatAs name pat`,
- `PatLit (LitString s)` (desugared via `[]`/`(:)` char chain),
- Multiple `GuardedRhs` with `BoolGuard` and `PatGuard`,
- Per-branch `branchWhere :: [Statement]`.

`DesugarCase.hs` reuses the matrix compilation strategy of `src/PatternMatch.hs` (extended with `DataInfo` awareness and type-erased `PatCon` fields) to turn every `Case` into a nested tree of **flat, single-level** `LCase scrutinee [LAlt]` expressions plus local `LLet`/`LLetRec` bindings for `branchWhere` and sequential fallback blocks for failed guards.

---

## 6. `LIR` Data Definition, `lintLIR` & `evalLIR`

```haskell
module Compiler.LIR where

newtype LVar = LVar { unLVar :: Int } deriving (Eq, Ord, Show)

data LConTag = LConTag
    { conTagIndex :: !Int          -- 0-based constructor index in DataInfo
    , conName     :: !Identifier
    , conArity    :: !Int          -- Retained Explicit + Computational fields only
    } deriving (Eq, Ord, Show)

data LPrimOp
    = LPrimPure !PrimOp            -- Any of the 46 pure PrimOps (47 minus IntFold which lowers to LLetRec)
    | LPrimIO   !PrimOp            -- IOPutStr | IOPutStrLn | IOGetLine | IOReadFile | IOWriteFile (takes world token)
    deriving (Eq, Ord, Show)

data LAlt
    = LAltCon !LConTag ![LVar] !LExpr
    | LAltLit !Literal !LExpr
    | LAltDefault !LExpr
    deriving (Eq, Show)

data LExpr
    = LVarRef !LVar
    | LGlobal !Identifier
    | LLit !Literal
    | LUnitErased                  -- Erased type, proof, void, or world token
    | LCon !LConTag ![LExpr]       -- Saturated constructor application
    | LLam !LVar !LExpr            -- Single-argument computational lambda
    | LApp !LExpr !LExpr
    | LPrim !LPrimOp ![LExpr]      -- Saturated primitive operation
    | LLet !LVar !LExpr !LExpr
    | LLetRec ![(LVar, LExpr)] !LExpr
    | LCase !LExpr ![LAlt]         -- Flat single-level pattern match (exhaustiveness already checked)
    | LUnreachable                 -- Absurd Void / Abort branch
    deriving (Eq, Show)

data LDecl = LDecl
    { ldeclName :: !Identifier
    , ldeclBody :: !LExpr
    } deriving (Eq, Show)
```

### `lintLIR` Static Invariants
Run automatically in `M1+` tests after `eraseModule`:
1. **Closed scope**: Every `LVarRef v` is bound by an enclosing `LLam`, `LLet`, `LLetRec`, or `LAltCon`; every `LGlobal g` exists in the `LModule` or `DataInfo` table.
2. **Saturated constructors & primitives**: `length args == conArity tag` in `LCon`; `length args == primRuntimeArity op` in `LPrim`.
3. **Flat patterns**: `LCase` alternatives contain only single-level `LAltCon`, `LAltLit`, or at most one trailing `LAltDefault`.
4. **No leaked elaboration artifacts**: Zero occurrences of `MetaVar`, `Hole`, `Universe`, `Pi`, `Identity`, `J`, or un-thunked `IOPure`/`IOBind`.

### `evalLIR` Reference Oracle
`evalLIR :: LEnv -> LExpr -> LValue` is a ~120-line call-by-value interpreter over `LIR` (`LValInt !Integer`, `LValFloat !Double`, `LValChar !Char`, `LValString !Text`, `LValCon !LConTag ![LVal]`, `LValClosure !LVar !LExpr !LEnv`, `LValErased`). It implements `executeLIO` by passing `LValErased` to an `IO` closure, providing an exact ground-truth bridge between `Evaluation.Eval` (`NbE`) and `LCNF` (`M2`) before a single line of LLVM IR is emitted.
