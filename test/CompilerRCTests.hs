{-# LANGUAGE OverloadedStrings #-}

module CompilerRCTests (testCompilerRC) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Lint (LCNFLintError (..), lintClosedLCNF)
import Compiler.LCNF.Ownership (insertReferenceCounts)
import Compiler.LCNF.RC (RCLintError (..), lintRC)
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

var :: Int -> VarId
var = VarId

owned, borrowed :: Int -> Param
owned n = Param (var n) RBoxed False
borrowed n = Param (var n) RBoxed True

local :: Int -> Arg
local = AVar . var

lit :: Integer -> Arg
lit = ALit . LitInt

ident :: String -> Identifier
ident = Identifier . Text.pack

succTag :: CtorTag
succTag = CtorTag 1 (Identifier "Succ") 1 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName succTag, succTag)]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

returning :: Int -> Code
returning = CReturn . local

prim :: PrimOp -> [Arg] -> LetVal
prim op = LValPrim (LPrimPure op)

check :: [FunDecl] -> Either [RCLintError] ()
check = lintRC . moduleOf

testCompilerRC :: IO ()
testCompilerRC = do
    let f = ident "f"
        x n = var n
        inc = CInc . x
        dec = CDec . x
        readsOnly = declaration "readsOnly" [borrowed 0] (CLet (owned 1) (prim IntAdd [local 0, lit 1]) (returning 1))
        ownsArg = declaration "ownsArg" [owned 0] (returning 0)

    -- the conservative insertion output verifies
    let looping =
            declaration "looping" [owned 0, owned 1]
                ( CJoin (JoinId 0) [owned 2, owned 3]
                    ( CCase (var 2)
                        [ AltLit (LitInt 0) (returning 3)
                        , AltDefault (CLet (owned 4) (prim IntSub [local 2, lit 1]) (CJump (JoinId 0) [local 4, local 3]))
                        ]
                    )
                    (CJump (JoinId 0) [local 0, local 1])
                )
        branching = declaration "branching" [borrowed 0, owned 1] (CCase (var 0) [AltCtor succTag [var 2] (returning 2), AltDefault (returning 1)])
        aliasFn = declaration "aliasFn" [owned 0] (CLet (owned 1) (LValArg (local 0)) (returning 1))
        stringFn = declaration "stringFn" [owned 0] (CLet (owned 1) (LValCtor succTag [ALit (LitString "s")]) (returning 1))
        representative = [looping, branching, aliasFn, stringFn, readsOnly, ownsArg]
    assert (either (const False) (\after -> lintRC after == Right ()) (insertReferenceCounts (moduleOf representative))) "inserted counts verify"

    -- moves and borrows
    assert (check [declaration "f" [owned 0] (returning 0)] == Right ()) "an owned parameter can be moved into the result"
    assert (check [declaration "f" [borrowed 0] (returning 0)] == Left [RCConsumeWithoutOwnership f (x 0)]) "a borrowed parameter cannot be returned without a reference"
    assert (check [declaration "f" [borrowed 0] (inc 0 (returning 0))] == Right ()) "a borrowed parameter can be returned after an inc"
    assert
        ( check [declaration "f" [owned 0] (CLet (owned 1) (LValCtor succTag [local 0]) (CLet (owned 2) (prim IntAdd [local 0, lit 1]) (dec 2 (returning 1))))]
            == Left [RCUseAfterConsume f (x 0)]
        )
        "a moved value cannot be used again"

    -- counts
    assert (check [declaration "f" [owned 0] (CReturn (lit 1))] == Left [RCLeakedReferences f [(x 0, 1)]]) "an ignored owned parameter leaks"
    assert (check [declaration "f" [owned 0] (inc 0 (returning 0))] == Left [RCLeakedReferences f [(x 0, 1)]]) "an extra inc leaks"
    assert (check [declaration "f" [owned 0] (dec 0 (dec 0 (CReturn (lit 1))))] == Left [RCDecrementWithoutOwnership f (x 0)]) "an extra dec is rejected"
    assert
        ( check [declaration "f" [owned 0] (CLet (owned 1) (LValCtor succTag [local 0]) (CLet (owned 2) (LValCtor succTag [local 0]) (dec 1 (dec 2 (CReturn (lit 1))))))]
            == Left [RCConsumeWithoutOwnership f (x 0)]
        )
        "consuming the same reference twice is rejected"

    -- calls
    assert (check [readsOnly, declaration "f" [borrowed 0] (CLet (owned 1) (LValDirect (ident "readsOnly") [local 0]) (returning 1))] == Right ()) "a borrowed call needs no reference"
    assert
        ( check [ownsArg, declaration "f" [borrowed 0] (CLet (owned 1) (LValDirect (ident "ownsArg") [local 0]) (returning 1))]
            == Left [RCConsumeWithoutOwnership f (x 0)]
        )
        "an owned call position needs a reference"

    -- cases
    assert
        ( check [declaration "f" [borrowed 0] (CCase (var 0) [AltCtor succTag [var 1] (CReturn (lit 1)), AltDefault (CReturn (lit 2))])]
            == Left [RCLeakedReferences f [(x 1, 1)]]
        )
        "an unreleased projected binder leaks in its branch"
    assert (check [declaration "f" [borrowed 0] (CCase (var 0) [AltCtor succTag [var 1] (dec 1 (CReturn (lit 1))), AltDefault (CReturn (lit 2))])] == Right ()) "a released projected binder is balanced"

    -- joins
    assert (either (const False) (\after -> lintRC after == Right ()) (insertReferenceCounts (moduleOf [looping]))) "a counted recursive join verifies"
    assert (check [looping] /= Right ()) "an uncounted recursive join does not verify"
    let leakingJump =
            declaration "f" [borrowed 0]
                ( CJoin (JoinId 0) [owned 1] (returning 1)
                    (CLet (owned 2) (prim IntAdd [lit 1, lit 2]) (CLet (owned 3) (prim IntAdd [lit 3, lit 4]) (CJump (JoinId 0) [local 2])))
                )
    assert (check [leakingJump] == Left [RCJumpBalance f (JoinId 0) [] [(x 3, 1)]]) "a jump that leaks a predecessor local reports the balance"
    let droppingJump =
            declaration "f" [owned 0]
                ( CJoin (JoinId 0) [owned 1] (dec 0 (returning 1))
                    (dec 0 (CLet (owned 2) (prim IntAdd [lit 1, lit 2]) (CJump (JoinId 0) [local 2])))
                )
    assert (check [droppingJump] == Left [RCJumpBalance f (JoinId 0) [(x 0, 1)] []]) "a jump that drops a preserved reference reports the balance"

    -- reset and reuse contracts
    assert
        ( check [declaration "f" [borrowed 0] (CLet (owned 1) (LValReset (var 0) 1) (dec 1 (CReturn (lit 1))))]
            == Left [RCConsumeWithoutOwnership f (x 0)]
        )
        "a reset needs an owned source"
    assert
        ( lintRC (moduleOf [declaration "f" [owned 0] (CLet (owned 1) (LValReset (var 0) (-1)) (dec 1 (CReturn (lit 1))))])
            == Left [RCStructural (LCNFResetCapacity f (-1))]
        )
        "a negative reset capacity is a structural error"

    -- representations and structure
    let erasedCount = FunDecl f [Param (var 0) RErased False] RErased (inc 0 (CReturn AErased)) False Small 0
    assert (lintRC (moduleOf [erasedCount]) == Left [RCCountNonBoxed f (x 0) RErased]) "counting a non-boxed value is rejected"
    let broken = moduleOf [declaration "f" [owned 0] (returning 9)]
    assert (lintRC broken == Left (map RCStructural (either id (const []) (lintClosedLCNF broken)))) "structural errors are wrapped"
    assert (lintRC broken == Left [RCStructural (LCNFUnboundVar f (x 9))]) "the wrapped error is exact"

    -- deterministic order
    let leaky name = declaration name [owned 0] (CReturn (lit 1))
    assert (check [leaky "b", leaky "a"] == Left [RCLeakedReferences (ident "a") [(x 0, 1)], RCLeakedReferences (ident "b") [(x 0, 1)]]) "errors follow declaration order"
    assert
        ( check
            [ declaration "f" [owned 0, owned 1]
                (CCase (var 0) [AltLit (LitInt 2) (dec 1 (CReturn (lit 2))), AltDefault (dec 0 (CReturn (lit 1)))])
            ]
            == Left [RCLeakedReferences f [(x 0, 1)], RCLeakedReferences f [(x 1, 1)]]
        )
        "every branch is checked, in syntax order"

    -- recovery and conventions
    assert
        ( check [declaration "f" [owned 0] (CLet (owned 1) (LValCtor succTag [local 0]) (inc 0 (dec 1 (CReturn (lit 1)))))]
            == Left [RCUseAfterConsume f (x 0)]
        )
        "an inc of a moved value reports once and does not revive it"
    assert
        ( check [declaration "f" [borrowed 0] (CJoin (JoinId 0) [borrowed 1] (CReturn (lit 1)) (CJump (JoinId 0) [lit 5]))]
            == Left [RCBorrowedJoinParameter f (JoinId 0) (x 1)]
        )
        "a borrowed boxed join parameter is rejected on its own"
    assert
        ( check [declaration "f" [owned 0] (CLetRec [(owned 1, LValArg (AGlobal f))] (returning 0))]
            == Left [RCUnsupportedLetRec f]
        )
        "a letrec is reported and checking continues"

    -- simultaneous borrow and consume on the same variable at a call or ArraySet
    let borrowOwnCallee = declaration "borrowOwn" [borrowed 0, owned 1] (dec 1 (CReturn (lit 1)))
        badAliasCall = declaration "f" [owned 0] (CLet (owned 1) (LValDirect (ident "borrowOwn") [local 0, local 0]) (returning 1))
        goodAliasCall = declaration "f" [owned 0] (inc 0 (CLet (owned 1) (LValDirect (ident "borrowOwn") [local 0, local 0]) (dec 0 (returning 1))))
    assert
        (check [borrowOwnCallee, badAliasCall] == Left [RCUseAfterConsume f (x 0)])
        "borrowing and consuming the same owned variable without inc is rejected"
    assert
        (check [borrowOwnCallee, goodAliasCall] == Right ())
        "borrowing and consuming the same variable with inc before and dec after verifies"
    let badArrayAlias = declaration "f" [owned 0] (CLet (owned 1) (prim ArraySet [local 0, local 0, lit 1]) (returning 1))
        goodArrayAlias = declaration "f" [owned 0] (inc 0 (CLet (owned 1) (prim ArraySet [local 0, local 0, lit 1]) (dec 0 (returning 1))))
    assert
        (check [badArrayAlias] == Left [RCUseAfterConsume f (x 0)])
        "ArraySet borrowing and consuming the same variable without inc is rejected"
    assert
        (check [goodArrayAlias] == Right ())
        "ArraySet borrowing and consuming the same variable with inc verifies"
