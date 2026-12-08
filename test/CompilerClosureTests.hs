{-# LANGUAGE OverloadedStrings #-}

module CompilerClosureTests (testCompilerClosures) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (ClosureConvertError (..), freeVariablesCode, liftNonRecursiveClosures)
import Compiler.LCNF.Eval (evalLCNF)
import Compiler.LCNF.Lint (lintLCNF)
import Compiler.LCNF.Lower (lowerLIR)
import Compiler.LIR (LPrimOp (..))
import Compiler.LIR.Erase (eraseContext)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Compiler.LCNF.Eval (CValue (..))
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
testCompilerClosures prelude = do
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

    testLifting prelude

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (Identifier (Text.pack name)) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations = CModule Map.empty (Map.fromList [(funName d, d) | d <- declarations])

ident :: String -> Identifier
ident = Identifier . Text.pack

add :: Int -> Int -> Int -> Code -> Code
add result left right = CLet (param result) (LValPrim (LPrimPure IntAdd) [AVar (var left), AVar (var right)])

countClosures :: CModule -> Int
countClosures cmodule = sum [codeClosures (funBody d) | d <- Map.elems (cmoduleDeclarations cmodule)]
  where
    codeClosures code = case code of
        CLet _ value rest -> valueClosures value + codeClosures rest
        CLetRec bindings rest -> sum (map (valueClosures . snd) bindings) + codeClosures rest
        CJoin _ _ rhs body -> codeClosures rhs + codeClosures body
        CCase _ alternatives -> sum (map altClosures alternatives)
        _ -> 0
    valueClosures value = case value of
        LValClosure _ body -> 1 + codeClosures body
        _ -> 0
    altClosures alternative = case alternative of
        AltCtor _ _ body -> codeClosures body
        AltLit _ body -> codeClosures body
        AltDefault body -> codeClosures body

testLifting :: Context -> IO ()
testLifting prelude = do
    let adder name =
            declaration name [param 0, param 1]
                ( CLet (param 2)
                    (LValClosure [param 3] (add 4 0 3 (add 5 4 1 (CReturn (AVar (var 5))))))
                    (CLet (param 6) (LValApp (var 2) [ALit (LitInt 10)]) (CReturn (AVar (var 6))))
                )
        capturing =
            declaration "f" [param 0, param 1]
                ( CLet (param 2)
                    (LValClosure [param 3] (add 4 0 3 (add 5 4 1 (CReturn (AVar (var 5))))))
                    (CReturn (AVar (var 2)))
                )
        decl cmodule name = Map.lookup (ident name) (cmoduleDeclarations cmodule)
        lifted cmodule = either (const Nothing) Just (liftNonRecursiveClosures cmodule)

    assert
        ( case lifted (moduleOf [capturing]) of
            Just converted ->
                (fmap funBody (decl converted "f") == Just (CLet (param 2) (LValPap (ident "f_lam_0") [AVar (var 0), AVar (var 1)]) (CReturn (AVar (var 2)))))
                    && (fmap funParams (decl converted "f_lam_0") == Just [param 0, param 1, param 3])
                    && not (maybe True funIsGlobal (decl converted "f_lam_0"))
            Nothing -> False
        )
        "a closure capturing two variables lifts with sorted captures before its parameters"

    let adderModule = moduleOf [adder "g"]
    assert
        ( case lifted adderModule of
            Just converted ->
                evalLCNF adderModule (ident "g") [CValLit (LitInt 1), CValLit (LitInt 2)] == Right (CValLit (LitInt 13))
                    && evalLCNF converted (ident "g") [CValLit (LitInt 1), CValLit (LitInt 2)] == Right (CValLit (LitInt 13))
            Nothing -> False
        )
        "a captured adder evaluates identically before and after lifting"

    let nested =
            declaration "n" [param 0]
                ( CLet (param 1)
                    ( LValClosure [param 2]
                        ( CLet (param 3)
                            (LValClosure [param 4] (add 5 0 2 (add 6 5 4 (CReturn (AVar (var 6))))))
                            (CReturn (AVar (var 3)))
                        )
                    )
                    ( CLet (param 7) (LValApp (var 1) [ALit (LitInt 5)])
                        (CLet (param 8) (LValApp (var 7) [ALit (LitInt 7)]) (CReturn (AVar (var 8))))
                    )
                )
        nestedModule = moduleOf [nested]
    assert
        ( case lifted nestedModule of
            Just converted ->
                fmap funParams (decl converted "n_lam_0") == Just [param 0, param 2, param 4]
                    && fmap funParams (decl converted "n_lam_1") == Just [param 0, param 2]
                    && lintLCNF converted == Right ()
                    && evalLCNF nestedModule (ident "n") [CValLit (LitInt 1)] == Right (CValLit (LitInt 13))
                    && evalLCNF converted (ident "n") [CValLit (LitInt 1)] == Right (CValLit (LitInt 13))
            Nothing -> False
        )
        "a nested closure lifts the inner one first and both lint and evaluate"

    let siblings =
            declaration "s" [param 0]
                ( CLet (param 1) (LValClosure [param 2] (CReturn (AVar (var 0))))
                    (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 0)))) (CReturn (AVar (var 3))))
                )
    assert
        ( case lifted (moduleOf [siblings]) of
            Just converted ->
                case fmap funBody (decl converted "s") of
                    Just (CLet _ (LValPap first _) (CLet _ (LValPap second _) _)) -> first == ident "s_lam_0" && second == ident "s_lam_1"
                    _ -> False
            Nothing -> False
        )
        "sibling closures get distinct deterministic names"

    assert
        ( case lifted (moduleOf [capturing, declaration "f_lam_0" [param 0] (CReturn (AVar (var 0)))]) of
            Just converted -> Map.member (ident "f_lam_1") (cmoduleDeclarations converted) && fmap funParams (decl converted "f_lam_0") == Just [param 0]
            Nothing -> False
        )
        "an existing name is skipped"

    assert
        ( case lifted (moduleOf [declaration "f" [param 0] (CLet (param 1) (LValClosure [param 2] (CReturn (AVar (var 2)))) (CReturn (AVar (var 1))))]) of
            Just converted -> case fmap funBody (decl converted "f") of
                Just (CLet _ (LValPap name []) _) -> name == ident "f_lam_0"
                _ -> False
            Nothing -> False
        )
        "a closure without captures becomes a partial application with no arguments"

    let recursive =
            declaration "f" [param 0]
                ( CLetRec
                    [(param 1, LValClosure [param 2] (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 2)))) (CReturn (AVar (var 3)))))]
                    (CReturn (AVar (var 1)))
                )
    assert
        ( case lifted (moduleOf [recursive]) of
            Just converted -> case fmap funBody (decl converted "f") of
                Just (CLetRec [(_, LValClosure [_] (CLet _ (LValPap name [AVar captured]) _))] _) ->
                    name == ident "f_lam_0" && captured == var 2 && fmap funParams (decl converted "f_lam_0") == Just [param 2, param 4]
                _ -> False
            Nothing -> False
        )
        "an immediate letrec closure stays while its nested closure is lifted"
    assert
        ( case liftNonRecursiveClosures (moduleOf [declaration "f" [] (CReturn (AVar (var 9)))]) of
            Left (ClosureInputInvalid (_ : _)) -> True
            _ -> False
        )
        "invalid input is rejected"

    lirModule <- either (\errors -> fail ("prelude erase failed: " ++ show errors)) pure (eraseContext prelude)
    preludeModule <- either (\failure -> fail ("prelude lowering failed: " ++ show failure)) pure (lowerLIR lirModule)
    assert
        ( case liftNonRecursiveClosures preludeModule of
            Right converted ->
                lintLCNF converted == Right ()
                    && countClosures converted < countClosures preludeModule
                    && and
                        [ Map.lookup name (cmoduleDeclarations converted) == Just original
                        | (name, original) <- Map.toList (cmoduleDeclarations preludeModule)
                        , countClosures (moduleOf [original]) == 0
                        ]
            Left _ -> False
        )
        "the prelude converts, lints, and loses closures"
