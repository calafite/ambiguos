{-# LANGUAGE OverloadedStrings #-}

module CompilerReachableTests (testCompilerReachable) where

import AST (Identifier (..))
import Compiler.LCNF
import Compiler.LCNF.Reachable (ReachabilityError (..), retainReachable)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

ident :: String -> Identifier
ident = Identifier . Text.pack

zeroTag :: CtorTag
zeroTag = CtorTag 0 (Identifier "Zero") 0 False

declaration :: String -> Code -> FunDecl
declaration name body = FunDecl (ident name) [param 0] RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName zeroTag, zeroTag)]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

leaf :: Code
leaf = CReturn (AVar (var 0))

calling :: String -> Code
calling target = CLet (param 1) (LValDirect (ident target) [AVar (var 0)]) (CReturn (AVar (var 1)))

retained :: [String] -> [FunDecl] -> Either ReachabilityError [Identifier]
retained roots declarations = Map.keys . cmoduleDeclarations <$> retainReachable (map ident roots) (moduleOf declarations)

testCompilerReachable :: IO ()
testCompilerReachable = do
    assert (retained ["a"] [declaration "a" (calling "b"), declaration "b" (calling "c"), declaration "c" leaf, declaration "d" leaf] == Right (map ident ["a", "b", "c"])) "transitive direct calls are kept and unreachable code is dropped"
    assert (retained ["a"] [declaration "a" (calling "a")] == Right [ident "a"]) "self recursion terminates"
    assert (retained ["a"] [declaration "a" (calling "b"), declaration "b" (calling "a")] == Right (map ident ["a", "b"])) "mutual recursion terminates"
    assert (retained ["a"] [declaration "a" (CLet (param 1) (LValPap (ident "b") []) (CReturn (AVar (var 1)))), declaration "b" leaf] == Right (map ident ["a", "b"])) "partial applications are edges"
    assert (retained ["a"] [declaration "a" (CReturn (AGlobal (ident "b"))), declaration "b" leaf] == Right (map ident ["a", "b"])) "a global argument naming a declaration is an edge"
    assert (retained ["a"] [declaration "a" (CTailCall (ident "b") [AVar (var 0)]), declaration "b" leaf] == Right (map ident ["a", "b"])) "tail calls are edges"
    assert (retained ["a"] [declaration "a" (CCase (var 0) [AltDefault (calling "b")]), declaration "b" leaf] == Right (map ident ["a", "b"])) "edges inside case alternatives are found"
    assert (retained ["a"] [declaration "a" (CLet (param 1) (LValClosure [param 2] (calling "b")) (CReturn (AVar (var 1)))), declaration "b" leaf] == Right (map ident ["a", "b"])) "closure bodies are traversed"
    assert (retained [] [declaration "a" leaf] == Right []) "no roots keeps nothing"
    assert (retained ["missing"] [declaration "a" leaf] == Left (ReachabilityUnknownRoot (ident "missing"))) "an unknown root is rejected"
    assert
        ( case retainReachable [ident "a"] (moduleOf [declaration "a" (CReturn (AGlobal (ident "Zero")))]) of
            Right cmodule -> Map.member (ident "Zero") (cmoduleConstructors cmodule) && Map.keys (cmoduleDeclarations cmodule) == [ident "a"]
            Left _ -> False
        )
        "constructors are never edges and stay registered"
