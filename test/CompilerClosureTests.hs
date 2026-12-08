{-# LANGUAGE OverloadedStrings #-}

module CompilerClosureTests (testCompilerClosures) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Compiler.LIR (LPrimOp (..))
import qualified Data.Set as Set
import Support (assert)
import TypeChecker (Context)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

vars :: [Int] -> Set.Set VarId
vars = Set.fromList . map var

succTag, zeroTag :: CtorTag
zeroTag = CtorTag 0 (Identifier "Zero") 0 False
succTag = CtorTag 1 (Identifier "Succ") 1 False

testCompilerClosures :: Context -> IO ()
testCompilerClosures _ = do
    let free = freeVariablesCode
    assert (free (CLet (param 1) (LValArg (AVar (var 0))) (CReturn (AVar (var 1)))) == vars [0]) "let: rhs free, binder bound in the body"
    assert (free (CLet (param 1) (LValArg (AVar (var 1))) (CReturn (AVar (var 1)))) == vars [1]) "let: the binder is not in scope in its own rhs"
    assert
        ( free (CLetRec [(param 1, LValClosure [param 2] (CLet (param 3) (LValApp (var 1) [AVar (var 2), AVar (var 9)]) (CReturn (AVar (var 3)))))] (CReturn (AVar (var 1))))
            == vars [9]
        )
        "letrec: binders scope over every rhs and the body"
    assert (free (CJoin (JoinId 0) [param 1] (CReturn (AVar (var 1))) (CJump (JoinId 0) [AVar (var 5)])) == vars [5]) "join: params bind only the rhs"
    assert (free (CJoin (JoinId 0) [param 1] (CReturn (AVar (var 7))) (CJump (JoinId 0) [ALit (LitInt 1)])) == vars [7]) "join: the rhs contributes its free variables"
    assert
        ( free (CCase (var 0) [AltCtor succTag [var 1] (CReturn (AVar (var 1))), AltCtor zeroTag [] (CReturn (AVar (var 2))), AltDefault CUnreachable])
            == vars [0, 2]
        )
        "case: scrutinee free, constructor binders local to their alternative"
    assert (free (CLet (param 1) (LValProj 0 (var 3)) (CReturn (AVar (var 1)))) == vars [3]) "projection source is free"
    assert (free (CLet (param 1) (LValApp (var 4) [AVar (var 5), AGlobal (Identifier "g"), AErased]) (CReturn (AVar (var 1)))) == vars [4, 5]) "application function and arguments are free"
    assert (free (CLet (param 1) (LValCtor succTag [AVar (var 6)]) (CReturn (AVar (var 1)))) == vars [6]) "constructor arguments are free"
    assert (free (CLet (param 1) (LValPrim (LPrimPure IntAdd) [AVar (var 7), ALit (LitInt 1)]) (CReturn (AVar (var 1)))) == vars [7]) "primitive arguments are free"
    assert (free (CLet (param 1) (LValReset (var 8)) (CLet (param 2) (LValReuse (var 1) succTag [AVar (var 9)]) (CReturn (AVar (var 2))))) == vars [8, 9]) "reset and reuse operands are free"
    assert
        ( free (CLet (param 1) (LValClosure [param 2] (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 0)))) (CReturn (AVar (var 2))))) (CReturn (AVar (var 1))))
            == vars [0]
        )
        "a nested closure captures through its enclosing closure"
    assert (free (CTailCall (Identifier "f") [AVar (var 3), AGlobal (Identifier "g")]) == vars [3]) "global names are not variables"
