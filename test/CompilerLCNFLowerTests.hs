{-# LANGUAGE OverloadedStrings #-}

module CompilerLCNFLowerTests (testCompilerLCNFLower) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (lintLCNF)
import Compiler.LCNF.Lower (LowerError (..), lowerLIR)
import qualified Compiler.LIR as L
import Compiler.LIR.Erase (eraseContext)
import qualified Compiler.LIR.Eval as E
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert, defineOrDie)
import TypeChecker (Context)

zeroTag, succTag :: L.LConTag
zeroTag = L.LConTag 0 (Identifier "Zero") 0
succTag = L.LConTag 1 (Identifier "Succ") 1

lmoduleOf :: [(Identifier, L.LExpr)] -> L.LModule
lmoduleOf declarations =
    L.LModule
        { L.lmoduleConstructors = Map.fromList [(L.conName t, t) | t <- [zeroTag, succTag]]
        , L.lmoduleDeclarations = Map.fromList [(n, L.LDecl n body) | (n, body) <- declarations]
        }

lowerOne :: L.LExpr -> Either LowerError Code
lowerOne body = do
    cmodule <- lowerLIR (lmoduleOf [(Identifier "f", body)])
    maybe (Left (LowerInvalidLIR [])) (Right . funBody) (Map.lookup (Identifier "f") (cmoduleDeclarations cmodule))

x, y, z :: L.LVar
x = L.LVar 0
y = L.LVar 1
z = L.LVar 2

lit :: Integer -> L.LExpr
lit = L.LLit . LitInt

codeJoins :: Code -> [JoinId]
codeJoins code = case code of
    CLet _ value rest -> valueJoins value ++ codeJoins rest
    CLetRec bindings rest -> concatMap (valueJoins . snd) bindings ++ codeJoins rest
    CJoin j _ rhs body -> j : codeJoins rhs ++ codeJoins body
    CCase _ alternatives -> concatMap altJoins alternatives
    _ -> []
  where
    valueJoins value = case value of
        LValClosure _ body -> codeJoins body
        _ -> []
    altJoins alternative = case alternative of
        AltCtor _ _ body -> codeJoins body
        AltLit _ body -> codeJoins body
        AltDefault body -> codeJoins body

codeJumps :: Code -> [JoinId]
codeJumps code = case code of
    CLet _ value rest -> valueJumps value ++ codeJumps rest
    CLetRec bindings rest -> concatMap (valueJumps . snd) bindings ++ codeJumps rest
    CJoin _ _ rhs body -> codeJumps rhs ++ codeJumps body
    CJump j _ -> [j]
    CCase _ alternatives -> concatMap altJumps alternatives
    _ -> []
  where
    valueJumps value = case value of
        LValClosure _ body -> codeJumps body
        _ -> []
    altJumps alternative = case alternative of
        AltCtor _ _ body -> codeJumps body
        AltLit _ body -> codeJumps body
        AltDefault body -> codeJumps body

toCValue :: E.LValue -> Maybe CValue
toCValue value = case value of
    E.LValLit literal -> Just (CValLit literal)
    E.LValCon tag fields -> CValCon (CtorTag (L.conTagIndex tag) (L.conName tag) (L.conArity tag) False) <$> mapM toCValue fields
    E.LValErased -> Just CValErased
    E.LValClosure {} -> Nothing

probeSource :: Text.Text
probeSource =
    Text.unlines
        [ "diffNested :: Maybe (Maybe Int) -> Int"
        , "diffNested value = case value of"
        , "    Just (Just n) -> n + 1"
        , "    _ -> 0"
        , "diffGuard :: Int -> Int"
        , "diffGuard n = case n of"
        , "    x | x > 10 -> 1"
        , "      | x > 5 -> 2"
        , "    _ -> 3"
        , "diffWhere :: Maybe Int -> Int"
        , "diffWhere value = case value of"
        , "    Just n -> result"
        , "      where result = n * 2"
        , "    Nothing -> 0"
        , "probe1 :: Int"
        , "probe1 = 1 + 2 * 3"
        , "probe2 :: Int"
        , "probe2 = div 7 2"
        , "probe3 :: Int"
        , "probe3 = length [1, 2, 3]"
        , "probe4 :: [Int]"
        , "probe4 = map (\\x -> x + 1) [1, 2, 3]"
        , "probe5 :: Int"
        , "probe5 = foldr (\\x acc -> x + acc) 0 [1, 2, 3]"
        , "probe6 :: Int"
        , "probe6 = (\\f -> f (f 1)) (\\x -> x * 2)"
        , "probe7 :: Bool"
        , "probe7 = not True"
        , "probe8 :: Nat"
        , "probe8 = addition (Succ Zero) (Succ Zero)"
        , "probe9 :: [Int]"
        , "probe9 = reverse [1, 2, 3]"
        , "probe10 :: [Int]"
        , "probe10 = take 2 [1, 2, 3]"
        , "probe11 :: Int"
        , "probe11 = primIntFold 5 0 (\\i acc -> acc + i)"
        , "probe12 :: Int"
        , "probe12 = diffNested (Just (Just 4))"
        , "probe13 :: Int"
        , "probe13 = diffNested (Just Nothing)"
        , "probe14 :: Int"
        , "probe14 = diffGuard 11"
        , "probe15 :: Int"
        , "probe15 = diffGuard 7"
        , "probe16 :: Int"
        , "probe16 = diffGuard 1"
        , "probe17 :: Int"
        , "probe17 = diffWhere (Just 5)"
        , "probe18 :: Int"
        , "probe18 = diffWhere Nothing"
        , "probe19 :: String"
        , "probe19 = show 5"
        , "probe20 :: Ordering"
        , "probe20 = compare 1 2"
        , "probe21 :: (Int, Bool)"
        , "probe21 = (1, True)"
        , "probe22 :: Maybe Int"
        , "probe22 = fmap (\\x -> x + 1) (Just 2)"
        , "probe23 :: [Int]"
        , "probe23 = [1, 2] ++ [3]"
        , "probe24 :: String"
        , "probe24 = \"ab\" ++ \"cd\""
        , "probe25 :: Maybe (Id Nat Zero Zero)"
        , "probe25 = Just (Refl Nat Zero)"
        , "probe26 :: [Int]"
        , "probe26 = filter (\\x -> x > 1) [1, 2, 3]"
        ]

testCompilerLCNFLower :: Context -> IO ()
testCompilerLCNFLower prelude = do
    let f = Identifier "f"
        everyForm =
            L.LLam x
                ( L.LLet y (L.LPrim (L.LPrimPure IntAdd) [L.LVarRef x, lit 1])
                    ( L.LLetRec [(z, L.LLam y (L.LApp (L.LVarRef z) (L.LVarRef y)))]
                        ( L.LCase (L.LVarRef y)
                            [ L.LAltCon succTag [x] (L.LCon succTag [L.LGlobal (Identifier "Zero")])
                            , L.LAltLit (LitInt 0) L.LUnitErased
                            , L.LAltDefault (L.LApp (L.LVarRef z) (lit 2))
                            ]
                        )
                    )
                )
    assert (either (const False) (const True) (lowerLIR (lmoduleOf [(f, everyForm)]))) "every LIR form lowers and lints"

    assert
        ( case lowerOne (L.LLam x (L.LApp (L.LApp (L.LApp (L.LVarRef x) (lit 1)) (lit 2)) (lit 3))) of
            Right (CLet _ (LValApp _ [_, _, _]) (CReturn _)) -> True
            _ -> False
        )
        "an application spine becomes one call"
    assert
        ( case lowerOne (L.LApp (L.LGlobal (Identifier "f")) (lit 1)) of
            Right (CLet alias (LValArg (AGlobal _)) (CLet _ (LValApp callee _) (CReturn _))) -> callee == paramId alias
            _ -> False
        )
        "a non-variable function is aliased first"
    assert
        ( case lowerOne (L.LLam x (L.LLet y (L.LLam z (L.LVarRef x)) (L.LVarRef y))) of
            Right (CLet _ (LValClosure [_] (CReturn (AVar captured))) _) -> captured == VarId 0
            _ -> False
        )
        "a nested lambda captures the outer variable"
    assert
        ( case lowerOne (L.LLetRec [(z, L.LLam y (L.LApp (L.LVarRef z) (L.LVarRef y)))] (L.LVarRef z)) of
            Right (CLetRec [(binder, LValClosure [_] (CLet _ (LValApp callee _) _))] (CReturn (AVar result))) ->
                callee == paramId binder && result == paramId binder
            _ -> False
        )
        "a recursive closure refers to its own binder"

    let nested =
            L.LCase (lit 1)
                [ L.LAltLit (LitInt 1) (L.LCase (lit 2) [L.LAltDefault (lit 3)])
                , L.LAltDefault (lit 4)
                ]
    assert
        ( case lowerOne nested of
            Right code ->
                length (codeJoins code) == 2
                    && length (codeJoins code) == length (foldr (\j acc -> if j `elem` acc then acc else j : acc) [] (codeJoins code))
                    && not (null (codeJumps code))
            Left _ -> False
        )
        "nested cases use distinct joins"
    assert
        ( case lowerOne (L.LCase (lit 1) [L.LAltLit (LitInt 1) L.LUnreachable, L.LAltDefault (lit 2)]) of
            Right (CLet _ _ (CJoin _ _ _ (CCase _ [AltLit _ CUnreachable, AltDefault (CJump _ _)]))) -> True
            _ -> False
        )
        "an unreachable branch does not jump"
    assert
        ( lowerOne (L.LLetRec [(z, lit 1)] (L.LVarRef z)) == Left (LowerUnsupportedRecursiveRhs f z (lit 1))
        )
        "an eager recursive right-hand side is rejected precisely"
    assert
        ( case lowerOne (L.LVarRef x) of
            Left (LowerInvalidLIR (_ : _)) -> True
            _ -> False
        )
        "invalid LIR is rejected before lowering"
    assert
        ( case lowerLIR (lmoduleOf [(f, L.LCon succTag [lit 1])]) of
            Right cmodule -> all (not . ctorIsEnum) (Map.elems (cmoduleConstructors cmodule))
            Left _ -> False
        )
        "enum metadata is conservatively false"

    context <- defineOrDie prelude probeSource
    lirModule <- case eraseContext context of
        Right result -> pure result
        Left errors -> fail ("LCNF lowering setup failed to erase: " ++ show errors)
    preludeLir <- case eraseContext prelude of
        Right result -> pure result
        Left errors -> fail ("prelude erase failed: " ++ show errors)
    let preludeLowered = lowerLIR preludeLir
    assert
        ( case preludeLowered of
            Right cmodule ->
                Map.size (cmoduleDeclarations cmodule) == Map.size (L.lmoduleDeclarations preludeLir)
                    && lintLCNF cmodule == Right ()
                    && any (hasLetRec . funBody) (Map.elems (cmoduleDeclarations cmodule))
                    && any (not . null . codeJoins . funBody) (Map.elems (cmoduleDeclarations cmodule))
            Left _ -> False
        )
        "the whole prelude lowers, lints, and exercises letrec and joins"
    case lowerLIR lirModule of
        Left failure -> assert False ("probe module lowers: " ++ show failure)
        Right cmodule -> do
            let names = [Identifier (Text.pack ("probe" ++ show n)) | n <- [1 .. 26 :: Int], n /= 24]
                observe name = case E.evalModule lirModule name of
                    Right value | Just expected <- toCValue value -> Just (name, expected, evalLCNF cmodule name [])
                    _ -> Nothing
                observations = [o | Just o <- map observe names]
                mismatches = [(name, expected, actual) | (name, expected, actual) <- observations, actual /= Right expected]
            assert (length observations >= 20) ("at least twenty probes are comparable: " ++ show (length observations))
            assert (null mismatches) ("LIR and LCNF evaluation agree: " ++ show mismatches)
  where
    hasLetRec code = case code of
        CLetRec _ _ -> True
        CLet _ value rest -> valueHas value || hasLetRec rest
        CJoin _ _ rhs body -> hasLetRec rhs || hasLetRec body
        CCase _ alternatives -> any altHas alternatives
        _ -> False
    valueHas value = case value of
        LValClosure _ body -> hasLetRec body
        _ -> False
    altHas alternative = case alternative of
        AltCtor _ _ body -> hasLetRec body
        AltLit _ body -> hasLetRec body
        AltDefault body -> hasLetRec body
