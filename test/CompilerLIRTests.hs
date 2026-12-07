{-# LANGUAGE OverloadedStrings #-}

module CompilerLIRTests (testCompilerLIR) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LIR
import Compiler.LIR.Lint (LintError (..), lintModule, primRuntimeArity)
import qualified Data.Map.Strict as Map
import Support (assert)

tagFalse, tagTrue, tagZero, tagSucc :: LConTag
tagFalse = LConTag 0 (Identifier "False") 0
tagTrue = LConTag 1 (Identifier "True") 0
tagZero = LConTag 0 (Identifier "Zero") 0
tagSucc = LConTag 1 (Identifier "Succ") 1

moduleWith :: [(Identifier, LExpr)] -> LModule
moduleWith declarations =
    LModule
        { lmoduleConstructors = Map.fromList [(conName t, t) | t <- [tagFalse, tagTrue, tagZero, tagSucc]]
        , lmoduleDeclarations = Map.fromList [(n, LDecl n body) | (n, body) <- declarations]
        }

int :: Integer -> LExpr
int = LLit . LitInt

x, y :: LVar
x = LVar 0
y = LVar 1

lintErrors :: LExpr -> [LintError]
lintErrors body = either id (const []) (lintModule (moduleWith [(Identifier "d", body)]))

testCompilerLIR :: IO ()
testCompilerLIR = do
    let identityModule = moduleWith [(Identifier "id", LLam x (LVarRef x))]
    assert (lintModule identityModule == Right ()) "identity module lints"

    let d = Identifier "d"
        bad = moduleWith [(Identifier "a", LVarRef x), (Identifier "b", LGlobal (Identifier "nope"))]
    assert
        (lintModule bad == Left [LintUnboundLocal (Identifier "a") x, LintUnboundGlobal (Identifier "b") (Identifier "nope")])
        "all errors are collected in declaration order"

    assert (lintErrors (LCon tagSucc []) == [LintConstructorArity d tagSucc 0]) "constructor arity"
    assert
        (lintErrors (LCon tagSucc{conArity = 2} [int 1, int 2]) == [LintConstructorTagMismatch d tagSucc tagSucc{conArity = 2}])
        "constructor tag must match the registry"
    assert
        (lintErrors (LCon (LConTag 0 (Identifier "Mystery") 0) []) == [LintUnknownConstructor d (LConTag 0 (Identifier "Mystery") 0)])
        "unknown constructor"
    assert
        (lintErrors (LCase (LCon tagZero []) [LAltCon tagSucc [] (int 0)]) == [LintAlternativeBinderCount d tagSucc 0])
        "alternative binder count"

    assert (lintErrors (LLetRec [(x, int 1), (x, int 2)] (LVarRef x)) == [LintDuplicateLetRecBinder d x]) "duplicate letrec binder"
    assert
        (lintErrors (LCase (int 1) [LAltDefault (int 0), LAltLit (LitInt 1) (int 1)]) == [LintDefaultNotLast d])
        "default must be last"
    assert
        (lintErrors (LCase (int 1) [LAltDefault (int 0), LAltDefault (int 1)]) == [LintMultipleDefaults d])
        "multiple defaults"
    assert
        ( lintErrors (LCase (int 1) [LAltLit (LitInt 1) (int 0), LAltLit (LitInt 1) (int 1)])
            == [LintDuplicateLiteralAlternative d (LitInt 1)]
        )
        "duplicate literal alternative"

    assert (lintErrors (LLet x (LVarRef x) (LVarRef x)) == [LintUnboundLocal d x]) "let binder is not in its own value"
    assert (lintErrors (LLetRec [(x, LLam y (LApp (LVarRef x) (LVarRef y)))] (LVarRef x)) == []) "letrec binders see themselves"

    assert
        (lintErrors (LPrim (LPrimPure IOPutStr) [LUnitErased]) == [LintInvalidPrimitive d (LPrimPure IOPutStr)])
        "IO op as pure primitive"
    assert
        (lintErrors (LPrim (LPrimIO IntAdd) [int 1, int 2]) == [LintInvalidPrimitive d (LPrimIO IntAdd)])
        "pure op as IO primitive"
    assert
        (lintErrors (LPrim (LPrimPure IntFold) []) == [LintInvalidPrimitive d (LPrimPure IntFold)])
        "IntFold is lowered structurally"
    assert
        (lintErrors (LPrim (LPrimPure IntAdd) [int 1]) == [LintPrimitiveArity d (LPrimPure IntAdd) 2 1])
        "primitive arity"
    assert (primRuntimeArity (LPrimIO IOWriteFile) == Just 3 && primRuntimeArity (LPrimPure IOBind) == Nothing) "runtime arities"
