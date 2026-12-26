{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-23
module CompilerMotiveTests (testCompilerMotives) where

import AST (Identifier (..), Literal (..))
import Compiler.LIR (LDecl (..), LExpr (..), LModule (..))
import Compiler.LIR.Erase (EraseError (..), eraseSelectedDefinitions)
import Compiler.LIR.Eval (LValue (..), evalExpression)
import Compiler.LIR.Lint (lintModule)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert, defineOrDie)
import TypeChecker (Context)

motiveSource :: Text.Text
motiveSource =
    Text.unlines
        [ "explicitNat :: Nat -> Nat"
        , "explicitNat n = case n as m return Nat of { Zero -> Zero; Succ k -> k }"
        , "Box :: Bool -> Type"
        , "Box True = Int"
        , "Box False = Nat"
        , "boxCase :: (b :: Bool) -> Box b"
        , "boxCase b = case b as c return Box c of { True -> 7; False -> Zero }"
        , "data Lift (p :: Prop) = Lift p"
        , "Fam :: Bool -> Type"
        , "Fam True = Int"
        , "Fam False = Lift (Id Nat Zero Zero)"
        , "famCase :: (b :: Bool) -> Fam b"
        , "famCase b = case b as c return Fam c of { True -> 7; False -> Lift (Refl Nat Zero) }"
        , "selfRef :: (b :: Bool) -> Fam b"
        , "selfRef b = case b as c return Fam b of { True -> 7; False -> Lift (Refl Nat Zero) }"
        , "nestedMotive :: Maybe Nat -> Nat"
        , "nestedMotive m = case m as x return Nat of { Just (Succ n) -> n; _ -> Zero }"
        , "stuckMotive :: (b :: Bool) -> (d :: Bool) -> Fam d -> Fam d"
        , "stuckMotive b d x = case b as c return Fam d of { True -> x; False -> x }"
        ]

testCompilerMotives :: Context -> IO ()
testCompilerMotives prelude = do
    context <- defineOrDie prelude motiveSource
    let select names = eraseSelectedDefinitions context (map Identifier names)
        linted names = case select names of
            Right lmodule | lintModule lmodule == Right () -> Just lmodule
            _ -> Nothing
        constructor m name = case Map.lookup (Identifier name) (lmoduleConstructors m) of
            Just tag -> LCon tag []
            Nothing -> LUnreachable
        valueOf m name = case Map.lookup (Identifier name) (lmoduleConstructors m) of
            Just tag -> LValCon tag []
            Nothing -> LValErased
        call m name argument = evalExpression m (LApp (LGlobal (Identifier name)) argument)

    assert
        ( case linted ["explicitNat"] of
            Just m ->
                call m "explicitNat" (constructor m "Zero") == Right (valueOf m "Zero")
                    && call m "explicitNat" (LCon (maybe (error "Succ") id (Map.lookup (Identifier "Succ") (lmoduleConstructors m))) [constructor m "Zero"]) == Right (valueOf m "Zero")
            Nothing -> False
        )
        "a non-dependent explicit motive erases"
    assert
        ( case linted ["boxCase"] of
            Just m ->
                call m "boxCase" (constructor m "True") == Right (LValLit (LitInt 7))
                    && call m "boxCase" (constructor m "False") == Right (valueOf m "Zero")
            Nothing -> False
        )
        "a computational family motive erases each branch"
    let mixed name = case linted [name] of
            Just m ->
                call m name (constructor m "True") == Right (LValLit (LitInt 7))
                    && call m name (constructor m "False") == Right (valueOf m "Lift")
                    && "Lift" `isInfixOf` maybe "" show (fmap ldeclBody (Map.lookup (Identifier name) (lmoduleDeclarations m)))
            Nothing -> False
    assert (mixed "famCase") "a mixed value/lifted proof family keeps the lifted proof branch without storage"
    assert (mixed "selfRef") "a motive naming the scrutinee variable is instantiated at the matched value"
    assert
        ( case select ["nestedMotive"] of
            Left [UnsupportedDependentCaseDesugaring _] -> True
            _ -> False
        )
        "a motive with nested patterns is rejected"
    assert
        ( case select ["stuckMotive"] of
            Left [UnsupportedDependentBranchType _] -> True
            _ -> False
        )
        "a stuck type-level motive is rejected"
