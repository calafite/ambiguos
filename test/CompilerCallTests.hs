{-# LANGUAGE OverloadedStrings #-}

module CompilerCallTests (testCompilerCalls) where

import AST (Identifier (..), Literal (..))
import Compiler.LCNF
import Compiler.LCNF.Calls (CallPassError (..), rewriteKnownCalls)
import Compiler.LCNF.Lint (LCNFLintError (..), lintClosedLCNF)
import qualified Data.Map.Strict as Map
import Support (assert)
import TypeChecker (Context)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

ident :: String -> Identifier
ident = Identifier . read . show

zeroTag :: CtorTag
zeroTag = CtorTag 0 (Identifier "Zero") 0 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName zeroTag, zeroTag)]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

-- | Callees of arity one, two and three that just return their first parameter.
callees :: [FunDecl]
callees = [declaration ("callee" ++ show n) [param i | i <- [100 .. 99 + n]] (CReturn (AVar (var 100))) | n <- [1 .. 3 :: Int]]

lit :: Integer -> Arg
lit = ALit . LitInt

callerBody :: [FunDecl] -> Code -> Maybe Code
callerBody extra body = do
    rewritten <- either (const Nothing) Just (rewriteKnownCalls (moduleOf (declaration "caller" [param 0] body : extra)))
    funBody <$> Map.lookup (ident "caller") (cmoduleDeclarations rewritten)

testCompilerCalls :: Context -> IO ()
testCompilerCalls _ = do
    let rewrite = callerBody callees
        returning n = CReturn (AVar (var n))
        global name = AGlobal (ident name)

    assert
        ( rewrite (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValApp (var 1) [AVar (var 0), lit 1]) (returning 2)))
            == Just (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValDirect (ident "callee2") [AVar (var 0), lit 1]) (returning 2)))
        )
        "an exact call of a global alias becomes direct"
    assert
        ( rewrite (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValArg (AVar (var 1))) (CLet (param 3) (LValApp (var 2) [lit 1, lit 2]) (returning 3))))
            == Just (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValArg (AVar (var 1))) (CLet (param 3) (LValDirect (ident "callee2") [lit 1, lit 2]) (returning 3))))
        )
        "aliases of aliases stay known"
    assert
        ( rewrite (CLet (param 1) (LValPap (ident "callee3") [AVar (var 0)]) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (returning 2)))
            == Just (CLet (param 1) (LValPap (ident "callee3") [AVar (var 0)]) (CLet (param 2) (LValDirect (ident "callee3") [AVar (var 0), lit 1, lit 2]) (returning 2)))
        )
        "a partial application's captures come first"
    assert
        ( rewrite (CLet (param 1) (LValArg (global "callee3")) (CLet (param 2) (LValApp (var 1) [AVar (var 0)]) (CLet (param 3) (LValApp (var 2) [lit 1, lit 2]) (returning 3))))
            == Just (CLet (param 1) (LValArg (global "callee3")) (CLet (param 2) (LValPap (ident "callee3") [AVar (var 0)]) (CLet (param 3) (LValDirect (ident "callee3") [AVar (var 0), lit 1, lit 2]) (returning 3))))
        )
        "an under-saturated call becomes a tracked partial application"
    let overApplied = CLet (param 1) (LValArg (global "callee1")) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (returning 2))
    assert (rewrite overApplied == Just overApplied) "an over-saturated call stays indirect"
    let constructorAlias = CLet (param 1) (LValArg (global "Zero")) (CLet (param 2) (LValApp (var 1) [lit 1]) (returning 2))
    assert (rewrite constructorAlias == Just constructorAlias) "constructor globals are not declarations"
    assert
        ( rewrite
            ( CLet (param 1) (LValArg (global "callee1"))
                ( CJoin (JoinId 0) [param 5] (returning 5)
                    ( CCase (var 0)
                        [ AltCtor zeroTag [] (CLet (param 2) (LValApp (var 1) [lit 1]) (CJump (JoinId 0) [AVar (var 2)]))
                        , AltDefault (CLet (param 3) (LValApp (var 1) [lit 2]) (CJump (JoinId 0) [AVar (var 3)]))
                        ]
                    )
                )
            )
            == Just
                ( CLet (param 1) (LValArg (global "callee1"))
                    ( CJoin (JoinId 0) [param 5] (returning 5)
                        ( CCase (var 0)
                            [ AltCtor zeroTag [] (CLet (param 2) (LValDirect (ident "callee1") [lit 1]) (CJump (JoinId 0) [AVar (var 2)]))
                            , AltDefault (CLet (param 3) (LValDirect (ident "callee1") [lit 2]) (CJump (JoinId 0) [AVar (var 3)]))
                            ]
                        )
                    )
                )
        )
        "known calls are rewritten through joins and case branches"
    assert
        ( rewrite (CLet (param 1) (LValApp (var 0) [lit 1]) (returning 1)) == Just (CLet (param 1) (LValApp (var 0) [lit 1]) (returning 1))
        )
        "a parameter call is unknown and stays indirect"

    let lintOf body = lintClosedLCNF (moduleOf (declaration "caller" [param 0] body : callees))
        arityOk = CLet (param 1) (LValDirect (ident "callee2") [lit 1, lit 2]) (CLet (param 2) (LValPap (ident "callee3") [lit 1, lit 2]) (CTailCall (ident "callee1") [lit 3]))
    assert (lintOf arityOk == Right ()) "exact direct, strict partial and exact tail arities lint"
    assert
        ( lintOf (CLet (param 1) (LValDirect (ident "callee2") [lit 1]) (returning 1))
            == Left [LCNFDirectCallArity (ident "caller") (ident "callee2") 2 1]
        )
        "a short direct call is rejected"
    assert
        ( lintOf (CLet (param 1) (LValDirect (ident "callee1") [lit 1, lit 2]) (returning 1))
            == Left [LCNFDirectCallArity (ident "caller") (ident "callee1") 1 2]
        )
        "a long direct call is rejected"
    assert
        ( lintOf (CTailCall (ident "callee2") [lit 1]) == Left [LCNFDirectCallArity (ident "caller") (ident "callee2") 2 1]
        )
        "a tail call needs the exact arity"
    assert
        ( lintOf (CLet (param 1) (LValPap (ident "callee2") [lit 1, lit 2]) (returning 1))
            == Left [LCNFPapArity (ident "caller") (ident "callee2") 2 2]
        )
        "a saturated partial application is rejected"
    assert
        ( lintOf (CLet (param 1) (LValDirect (ident "Zero") []) (returning 1)) == Left [LCNFNotADeclaration (ident "caller") (ident "Zero")]
        )
        "unknown-target errors stay primary"
    assert
        ( case rewriteKnownCalls (moduleOf [declaration "bad" [param 0] (CReturn (AVar (var 9)))]) of
            Left (CallPassInvalid (_ : _)) -> True
            _ -> False
        )
        "invalid input is rejected"
