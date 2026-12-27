{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-27

module CompilerLIRTests (testCompilerLIR) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LIR
import Compiler.LIR.Eval (EvalError (..), LValue (..), evalExpression, evalModule)
import Compiler.LIR.Lint (LintError (..), lintModule, primRuntimeArity)
import Compiler.LIR.Pretty (renderLModule)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import GHC.Float (castWord64ToDouble)
import Support (assert, floatLiteral)

tagFalse, tagTrue, tagZero, tagSucc :: LConTag
tagFalse = LConTag 0 (Identifier "False") 0
tagTrue = LConTag 1 (Identifier "True") 0
tagZero = LConTag 0 (Identifier "Zero") 0
tagSucc = LConTag 1 (Identifier "Succ") 1

moduleWith :: [(Identifier, LExpr)] -> LModule
moduleWith declarations =
    LModule
        { lmoduleConstructors = Map.fromList [(conName t, t) | t <- [tagFalse, tagTrue, tagZero, tagSucc]]
        , lmoduleDeclarations = Map.fromList [(n, LDecl n 0 body) | (n, body) <- declarations]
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
    let nan = floatLiteral (castWord64ToDouble 0x7FF8000000000000)
        floatCase literals = lintErrors (LCase (int 1) [LAltLit literal (int 0) | literal <- literals])
    assert (floatCase [nan] == [] && floatCase [nan, nan] == []) "NaN alternatives never overlap"
    assert (floatCase [floatLiteral 0.0, floatLiteral (-0.0)] == []) "signed-zero patterns do not overlap"
    assert (floatCase [floatLiteral 1.5, floatLiteral 2.5] == []) "distinct floats do not overlap"
    assert
        (lintErrors (LCase (int 1) [LAltLit (LitInt 1) (int 0), LAltLit (LitInt 1) (int 1), LAltLit (LitInt 1) (int 2)]) == [LintDuplicateLiteralAlternative d (LitInt 1), LintDuplicateLiteralAlternative d (LitInt 1)])
        "each later repeat is reported"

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

    testEvaluator
    testPretty

tagNil, tagCons, tagNothing, tagJust :: LConTag
tagNil = LConTag 0 (Identifier "[]") 0
tagCons = LConTag 1 (Identifier ":") 2
tagNothing = LConTag 0 (Identifier "Nothing") 0
tagJust = LConTag 1 (Identifier "Just") 1

evalModuleWith :: [(Identifier, LExpr)] -> LModule
evalModuleWith declarations =
    let base = moduleWith declarations
     in base{lmoduleConstructors = foldr (\t -> Map.insert (conName t) t) (lmoduleConstructors base) [tagNil, tagCons, tagNothing, tagJust]}

evaluates :: LExpr -> Either EvalError LValue
evaluates = evalExpression (evalModuleWith [])

prim :: PrimOp -> [LExpr] -> LExpr
prim op = LPrim (LPrimPure op)

str :: Text.Text -> LExpr
str = LLit . LitString

lit :: Literal -> Either EvalError LValue
lit = Right . LValLit

testEvaluator :: IO ()
testEvaluator = do
    let identityModule = moduleWith [(Identifier "id", LLam x (LVarRef x))]
    assert (evalExpression identityModule (LApp (LGlobal (Identifier "id")) (int 7)) == lit (LitInt 7)) "id 7"
    assert (evalModule identityModule (Identifier "missing") == Left (UnboundGlobal (Identifier "missing"))) "missing declaration"

    let caseModule = LCase (LCon tagSucc [int 41])
    assert (evaluates (caseModule [LAltCon tagSucc [x] (prim IntAdd [LVarRef x, int 1])]) == lit (LitInt 42)) "constructor alternative binds fields"
    assert (evaluates (LCase (int 3) [LAltLit (LitInt 1) (int 10), LAltDefault (int 20)]) == lit (LitInt 20)) "default handles unmatched literal"
    assert (evaluates (LCase (LLit (floatLiteral (-0.0))) [LAltLit (floatLiteral 0.0) (int 10), LAltDefault (int 20)]) == lit (LitInt 20)) "LIR float matching distinguishes signed zero"
    assert (evaluates (LCase (LLit (floatLiteral 0.0)) [LAltLit (floatLiteral 0.0) (int 10), LAltDefault (int 20)]) == lit (LitInt 10)) "LIR float matching selects the exact pattern"
    assert (evaluates (LCase (LLit (floatLiteral (0 / 0))) [LAltLit (floatLiteral (0 / 0)) (int 10), LAltDefault (int 20)]) == lit (LitInt 20)) "LIR NaN matching reaches the default"
    assert (evaluates (LCase (int 3) [LAltLit (LitInt 1) (int 10)]) == Left (NoMatchingAlternative (LValLit (LitInt 3)))) "no matching alternative"
    assert (evaluates LUnreachable == Left UnreachableReached) "unreachable"
    assert (evaluates (LApp (int 1) (int 2)) == Left (NotAFunction (LValLit (LitInt 1)))) "non-function application"

    assert (evaluates (prim IntDiv [int (-7), int 3]) == lit (LitInt (-3))) "floored division"
    assert (evaluates (prim IntMod [int (-7), int 3]) == lit (LitInt 2)) "floored modulo"
    assert (evaluates (prim IntDiv [int 5, int 0]) == lit (LitInt 0)) "division by zero"
    assert (evaluates (prim IntMod [int 5, int 0]) == lit (LitInt 5)) "modulo by zero returns the dividend"
    assert (evaluates (prim IntMod [int (-7), int 0]) == lit (LitInt (-7))) "negative modulo by zero returns the dividend"
    assert (evaluates (prim IntPow [int 2, int (-1)]) == lit (LitInt 0)) "negative exponent"
    assert (evaluates (prim IntPow [int 2, int 10]) == lit (LitInt 1024)) "power"
    assert (evaluates (prim IntToChar [int (-1)]) == lit (LitChar '\0')) "invalid char"
    assert (evaluates (prim IntToChar [int 0xD800]) == lit (LitChar '\0')) "a surrogate is not a character"
    assert (evaluates (prim FloatToInt [LLit (floatLiteral (1 / 0))]) == lit (LitInt 0)) "infinite float to int"

    assert (evaluates (prim StringAppend [str "ab", str "c"]) == lit (LitString "abc")) "string append"
    assert (evaluates (prim StringLength [str "abc"]) == lit (LitInt 3)) "string length"
    assert (evaluates (prim StringIndex [str "abc", int 1]) == Right (LValCon tagJust [LValLit (LitChar 'b')])) "string index"
    assert (evaluates (prim StringIndex [str "abc", int (-1)]) == Right (LValCon tagNothing [])) "negative index"
    assert (evaluates (prim StringSlice [str "abcd", int 2]) == lit (LitString "cd")) "string slice"
    assert (evaluates (prim StringSlice [str "abcd", int (-5)]) == lit (LitString "abcd")) "negative slice"
    assert (evaluates (prim ListToString [prim StringToList [str "hi"]]) == lit (LitString "hi")) "string list round trip"
    assert
        (evaluates (prim StringToList [str "a"]) == Right (LValCon tagCons [LValLit (LitChar 'a'), LValCon tagNil []]))
        "string to list uses registered tags"
    assert (evaluates (prim FloatToString [LLit (floatLiteral 1.5)]) == lit (LitString "1.5")) "float to string"

    assert (evaluates (prim NatToInt [LCon tagSucc [LCon tagSucc [LCon tagZero []]]]) == lit (LitInt 2)) "nat to int"
    assert (evaluates (prim IntLt [int 1, int 2]) == Right (LValCon tagTrue [])) "comparison yields registered True"
    assert (evaluates (prim BoolEq [LCon tagTrue [], LCon tagFalse []]) == Right (LValCon tagFalse [])) "bool equality"
    assert
        (evalExpression emptyLModule (prim IntEq [int 1, int 1]) == Left (MissingConstructor (Identifier "True")))
        "missing Bool constructor is reported"

    assert (evaluates (LPrim (LPrimIO IOGetLine) [LUnitErased]) == Left (UnsupportedPrimitive (LPrimIO IOGetLine))) "IO is rejected"
    assert (evaluates (prim IOPutStr [str "x"]) == Left (InvalidPrimitive (LPrimPure IOPutStr))) "misclassified IO"
    assert (evaluates (prim IntAdd [int 1]) == Left (PrimitiveArityMismatch (LPrimPure IntAdd) 2 1)) "arity at runtime"
    assert
        (evaluates (prim IntAdd [int 1, str "x"]) == Left (PrimitiveTypeMismatch (LPrimPure IntAdd) [LValLit (LitInt 1), LValLit (LitString "x")]))
        "type mismatch"

    let letrec = LLetRec [(x, LLam y (LVarRef y)), (LVar 2, LApp (LVarRef x) (int 5))] (LVarRef (LVar 2))
    assert (evaluates letrec == lit (LitInt 5)) "letrec binders see each other"
    let mutual =
            evalModuleWith
                [ (Identifier "f", LLam x (LApp (LGlobal (Identifier "g")) (LVarRef x)))
                , (Identifier "g", LLam x (prim IntAdd [LVarRef x, int 1]))
                ]
    assert (evalExpression mutual (LApp (LGlobal (Identifier "f")) (int 1)) == lit (LitInt 2)) "globals are mutually visible"
    assert
        (evalExpression mutual (LApp (LGlobal (Identifier "Succ")) (int 1)) == Right (LValCon tagSucc [LValLit (LitInt 1)]))
        "a constructor used as a global is a curried function"

testPretty :: IO ()
testPretty = do
    let body =
            LLam
                x
                ( LLet
                    y
                    (LPrim (LPrimPure IntAdd) [LVarRef x, int 1])
                    ( LCase
                        (LVarRef y)
                        [ LAltCon tagJust [LVar 2] (LVarRef (LVar 2))
                        , LAltLit (LitInt 0) (LLit (LitString "zero"))
                        , LAltDefault LUnreachable
                        ]
                    )
                )
        lmodule = (evalModuleWith [(Identifier "second", LUnitErased), (Identifier "first", body)])
        rendered = renderLModule lmodule
        position fragment = Text.length (fst (Text.breakOn fragment rendered))
    assert (position "decl first" < position "decl second") "declarations render in ascending order"
    assert (renderLModule lmodule == rendered) "rendering is deterministic"
    assert ("decl first [dicts=0] =" `Text.isInfixOf` rendered) "rendering shows the dictionary arity"
    let withArity n expression = (moduleWith [(Identifier "d", expression)]){lmoduleDeclarations = Map.singleton (Identifier "d") (LDecl (Identifier "d") n expression)}
        twoLambdas = LLam x (LLam y (LVarRef x))
    assert (lintModule (withArity 2 twoLambdas) == Right () && lintModule (withArity 0 twoLambdas) == Right ()) "a dictionary arity within the leading lambdas lints"
    assert (lintModule (withArity (-1) twoLambdas) == Left [LintInvalidDictionaryArity (Identifier "d") (-1) 2]) "a negative dictionary arity is rejected"
    assert (lintModule (withArity 3 twoLambdas) == Left [LintInvalidDictionaryArity (Identifier "d") 3 2]) "a dictionary arity beyond the leading lambdas is rejected"
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` rendered) ("rendering contains " ++ Text.unpack fragment))
        ["\\%0 ->", "let %1 =", "(prim IntAdd %0 1)", "case %1 of", "Just#1/1 %2 ->", "0 ->", "\"zero\"", "_ ->", "unreachable", "con Just tag=1 arity=1"]
    assert (not (any (`Text.isInfixOf` rendered) ["fromList", "LVar", "Identifier {"])) "rendering has no derived Show noise"
