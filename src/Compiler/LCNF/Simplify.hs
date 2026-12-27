{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-27

{- | deterministic constant simplification of closed lcnf: pure primitives over
constants are folded with the lir evaluator's own semantics, projections and
cases over known values are reduced, and pure bindings that nothing uses are
removed. nothing is reordered and effects, calls and reference counts are
never dropped.
-}
module Compiler.LCNF.Simplify (
    SimplifyError (..),
    SimplifyStats (..),
    isTotalNonTrapping,
    simplifyLCNF,
) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (freeVariablesCode)
import Compiler.LCNF.Lint (LCNFLintError, lintClosedLCNF)
import Compiler.LIR (LConTag (..), LModule (..), LPrimOp (..))
import Compiler.LIR.Eval (LValue (LValCon, LValLit), applyPrimitive)
import Control.Monad.State.Strict (State, modify', runState)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (isNothing)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text
import GHC.Num.Integer (integerLog2)
import LiteralSemantics (literalPatternMatches)

-- | wrapped lint errors from before and after the pass.
data SimplifyError
    = SimplifyInvalid ![LCNFLintError]
    | SimplifyInvalidOutput ![LCNFLintError]
    deriving (Eq, Show)

data SimplifyStats = SimplifyStats
    { foldedPrimitives :: !Int
    , reducedCases :: !Int
    , reducedProjections :: !Int
    , removedBindings :: !Int
    }
    deriving (Eq, Show)

instance Semigroup SimplifyStats where
    SimplifyStats a b c d <> SimplifyStats a' b' c' d' = SimplifyStats (a + a') (b + b') (c + c') (d + d')

instance Monoid SimplifyStats where
    mempty = SimplifyStats 0 0 0 0

data Known
    = KnownArg Arg
    | KnownCtor CtorTag [Arg]

type Env = Map VarId Known

type Simplify = State SimplifyStats

simplifyLCNF :: CModule -> Either SimplifyError (CModule, SimplifyStats)
simplifyLCNF cmodule = do
    either (Left . SimplifyInvalid) Right (lintClosedLCNF cmodule)
    let (declarations, stats) =
            runState (mapM (simplifyDeclaration cmodule) (cmoduleDeclarations cmodule)) mempty
        result = cmodule{cmoduleDeclarations = declarations}
    either (Left . SimplifyInvalidOutput) Right (lintClosedLCNF result)
    pure (result, stats)

simplifyDeclaration :: CModule -> FunDecl -> Simplify FunDecl
simplifyDeclaration cmodule declaration = do
    body <- simplifyCode cmodule Map.empty (funBody declaration)
    pure declaration{funBody = body}

count :: (SimplifyStats -> SimplifyStats) -> Simplify ()
count = modify'

forget :: [VarId] -> Env -> Env
forget vars env = foldr Map.delete env vars

-- | follows aliases to a non-alias argument, stopping at a repeated variable.
resolveArg :: Env -> Arg -> Arg
resolveArg env = go Set.empty
  where
    go seen argument = case argument of
        AVar v | Set.notMember v seen, Just (KnownArg next) <- Map.lookup v env -> go (Set.insert v seen) next
        _ -> argument

{- | the variable an alias chain ends in; a variable-only position keeps its
own variable when the chain ends in a literal, global or erased value.
-}
resolveVar :: Env -> VarId -> VarId
resolveVar env v = case resolveArg env (AVar v) of
    AVar w -> w
    _ -> v

{- | the constructor and the fields that an argument is known to hold.
a text is a literal in the code and a list of characters for a match, so a known text has its first character and the
rest as fields.
-}
knownConstructor :: CModule -> Env -> Arg -> Maybe (CtorTag, [Arg])
knownConstructor cmodule env argument = case resolveArg env argument of
    AVar v | Just (KnownCtor tag fields) <- Map.lookup v env -> Just (tag, fields)
    AGlobal name | Just tag <- Map.lookup name constructors, ctorArity tag == 0 -> Just (tag, [])
    ALit (LitString text) -> case Text.uncons text of
        Nothing -> (\tag -> (tag, [])) <$> Map.lookup (Identifier "[]") constructors
        Just (character, rest) -> (\tag -> (tag, [ALit (LitChar character), ALit (LitString rest)])) <$> Map.lookup (Identifier ":") constructors
    _ -> Nothing
  where
    constructors = cmoduleConstructors cmodule

droppable :: LetVal -> Bool
droppable value = case value of
    LValArg _ -> True
    LValPap _ _ -> True
    LValClosure _ _ -> True
    LValCtor _ _ -> True
    LValProj _ _ -> True
    LValPrim (LPrimPure operation) _ -> isTotalNonTrapping operation
    _ -> False

-- | says whether evaluating an operation on valid arguments cannot fail.
isTotalNonTrapping :: PrimOp -> Bool
isTotalNonTrapping operation = case operation of
    IntDiv -> True
    IntMod -> True
    IntPow -> False
    FloatToInt -> False
    FloatTruncate -> False
    IntToChar -> False
    ArrayNew -> False
    ArrayGet -> False
    ArraySet -> False
    IntFold -> False
    IOPure -> False
    IOBind -> False
    IOPutStr -> False
    IOPutStrLn -> False
    IOGetLine -> False
    IOReadFile -> False
    IOWriteFile -> False
    NatToInt -> True
    IntNeg -> True
    IntAdd -> True
    IntSub -> True
    IntMul -> True
    IntEq -> True
    IntNeq -> True
    IntLt -> True
    IntLe -> True
    IntGt -> True
    IntGe -> True
    BoolEq -> True
    FloatNeg -> True
    FloatAdd -> True
    FloatSub -> True
    FloatMul -> True
    FloatDiv -> True
    FloatEq -> True
    FloatLt -> True
    FloatLe -> True
    FloatGt -> True
    FloatGe -> True
    FloatSqrt -> True
    FloatSin -> True
    FloatCos -> True
    FloatExp -> True
    FloatLog -> True
    IntToFloat -> True
    CharEq -> True
    CharToInt -> True
    StringAppend -> True
    StringEq -> True
    StringLength -> True
    StringIndex -> True
    StringSlice -> True
    StringToList -> True
    ListToString -> True
    IntToString -> True
    FloatToString -> True
    CharToString -> True
    ArrayLength -> True

simplifyCode :: CModule -> Env -> Code -> Simplify Code
simplifyCode cmodule = go
  where
    resolve env = map (resolveArg env)
    go env code = case code of
        CLet param value rest -> do
            value' <- simplifyValue env value
            folded <- fold env value'
            let env' = case folded of
                    LValArg argument -> Map.insert (paramId param) (KnownArg argument) env
                    LValCtor tag arguments -> Map.insert (paramId param) (KnownCtor tag arguments) env
                    _ -> Map.delete (paramId param) env
            rest' <- go env' rest
            if Set.notMember (paramId param) (freeVariablesCode rest') && droppable folded
                then do
                    count (\stats -> stats{removedBindings = removedBindings stats + 1})
                    pure rest'
                else pure (CLet param folded rest')
        CLetRec bindings rest -> do
            let inner = forget (map (paramId . fst) bindings) env
            bindings' <- mapM (\(param, value) -> (,) param <$> simplifyValue inner value) bindings
            CLetRec bindings' <$> go inner rest
        CJoin join params rhs body -> do
            body' <- go env body
            if Set.notMember join (usedJoins body')
                then pure body'
                else CJoin join params <$> go (forget (map paramId params) env) rhs <*> pure body'
        CJump join arguments -> pure (CJump join (resolve env arguments))
        CReturn argument -> pure (CReturn (resolveArg env argument))
        CTailCall target arguments -> pure (CTailCall target (resolve env arguments))
        CInc v rest -> CInc v <$> go env rest
        CDec v rest -> CDec v <$> go env rest
        CUnreachable -> pure CUnreachable
        CCase original alternatives ->
            let scrutinee = resolveVar env original
             in case reduceCase env scrutinee alternatives of
                    Just selected -> do
                        count (\stats -> stats{reducedCases = reducedCases stats + 1})
                        case selected of
                            Nothing -> pure CUnreachable
                            Just (body, bindings) -> go env (foldr (\(binder, field) inner -> CLet (Param binder RBoxed False) (LValArg field) inner) body bindings)
                    Nothing -> CCase scrutinee <$> mapM (alternative env) alternatives
    alternative env alt = case alt of
        AltCtor tag binders body -> AltCtor tag binders <$> go (forget binders env) body
        AltLit literal body -> AltLit literal <$> go env body
        AltDefault body -> AltDefault <$> go env body
    -- just nothing: no alternative is proven to match. just a selection keeps
    -- the body and the bindings needed by its fields. a text can be chosen by a literal and by a constructor.
    reduceCase env scrutinee alternatives
        | isNothing literal && isNothing constructor || not (null mismatched) = Nothing
        | otherwise = Just (select (concatMap chosen alternatives) alternatives)
      where
        literal = case resolveArg env (AVar scrutinee) of
            ALit known -> Just known
            _ -> Nothing
        constructor = knownConstructor cmodule env (AVar scrutinee)
        mismatched = [() | Just (tag, fields) <- [constructor], AltCtor candidate binders _ <- alternatives, candidate == tag, length binders /= length fields]
        chosen alt = case alt of
            AltLit candidate body -> [(body, []) | Just known <- [literal], literalPatternMatches known candidate]
            AltCtor candidate binders body -> [(body, zip binders fields) | Just (tag, fields) <- [constructor], candidate == tag]
            AltDefault _ -> []
    select matches alternatives = case matches of
        match : _ -> Just match
        [] -> case [body | AltDefault body <- alternatives] of
            body : _ -> Just (body, [])
            [] -> Nothing
    simplifyValue env value = case value of
        LValArg argument -> pure (LValArg (resolveArg env argument))
        LValApp function arguments -> pure (LValApp (resolveVar env function) (resolve env arguments))
        LValDirect target arguments -> pure (LValDirect target (resolve env arguments))
        LValPap target arguments -> pure (LValPap target (resolve env arguments))
        LValCtor tag arguments -> pure (LValCtor tag (resolve env arguments))
        LValPrim operation arguments -> pure (LValPrim operation (resolve env arguments))
        LValReuse token tag arguments -> pure (LValReuse (resolveVar env token) tag (resolve env arguments))
        LValClosure params body -> LValClosure params <$> go (forget (map paramId params) env) body
        LValProj index source -> pure (LValProj index (resolveVar env source))
        LValReset source capacity -> pure (LValReset (resolveVar env source) capacity)
    usedJoins :: Code -> Set JoinId
    usedJoins code = case code of
        CLet _ value rest -> valueJoins value <> usedJoins rest
        CLetRec bindings rest -> foldMap (valueJoins . snd) bindings <> usedJoins rest
        CJoin _ _ rhs body -> usedJoins rhs <> usedJoins body
        CJump join _ -> Set.singleton join
        CCase _ alternatives -> foldMap (usedJoins . altCode) alternatives
        CInc _ rest -> usedJoins rest
        CDec _ rest -> usedJoins rest
        _ -> Set.empty
      where
        valueJoins value = case value of
            LValClosure _ body -> usedJoins body
            _ -> Set.empty
        altCode alt = case alt of
            AltCtor _ _ body -> body
            AltLit _ body -> body
            AltDefault body -> body
    fold env value = case value of
        LValProj index source -> case knownConstructor cmodule env (AVar source) of
            Just (_, fields)
                | index >= 0
                , index < length fields -> do
                    count (\stats -> stats{reducedProjections = reducedProjections stats + 1})
                    pure (LValArg (resolveArg env (fields !! index)))
            _ -> pure value
        LValPrim (LPrimPure operation) arguments -> case foldPrimitive cmodule env operation arguments of
            Just result -> do
                count (\stats -> stats{foldedPrimitives = foldedPrimitives stats + 1})
                pure result
            Nothing -> pure value
        _ -> pure value

-- | pure primitives with platform-independent semantics worth folding.
foldable :: PrimOp -> Bool
foldable operation =
    operation
        `elem` [ IntNeg
               , IntAdd
               , IntSub
               , IntMul
               , IntDiv
               , IntMod
               , IntPow
               , IntEq
               , IntNeq
               , IntLt
               , IntLe
               , IntGt
               , IntGe
               , BoolEq
               , CharEq
               , CharToInt
               , IntToChar
               , IntToString
               , StringLength
               , StringAppend
               , StringEq
               , StringIndex
               , StringSlice
               , StringToList
               , ListToString
               , CharToString
               ]

maxBits :: Int
maxBits = 4096

maxCharacters :: Int
maxCharacters = 65536

bitLength :: Integer -> Int
bitLength n = if n == 0 then 0 else fromIntegral (integerLog2 (abs n)) + 1

foldPrimitive :: CModule -> Env -> PrimOp -> [Arg] -> Maybe LetVal
foldPrimitive cmodule env operation arguments
    | not (foldable operation) = Nothing
    | otherwise = do
        values <- mapM (toValue . resolveArg env) arguments
        if boundedInputs values && boundedPower values
            then case applyPrimitive lirModule (LPrimPure operation) values of
                Right result | boundedResult result -> fromValue result
                _ -> Nothing
            else Nothing
  where
    lirModule = LModule (Map.map (\tag -> LConTag (ctorIndex tag) (ctorName tag) (ctorArity tag)) (cmoduleConstructors cmodule)) Map.empty
    toValue argument = case argument of
        ALit literal -> Just (LValLit literal)
        AGlobal name
            | Just tag <- Map.lookup name (cmoduleConstructors cmodule), ctorArity tag == 0 -> Just (LValCon (lirTag tag) [])
        AVar v | Just (KnownCtor tag fields) <- Map.lookup v env -> LValCon (lirTag tag) <$> mapM (toValue . resolveArg env) fields
        _ -> Nothing
    lirTag tag = LConTag (ctorIndex tag) (ctorName tag) (ctorArity tag)
    boundedInputs = all inputBounded
    inputBounded value = case value of
        LValLit (LitInt n) -> bitLength n <= maxBits
        LValLit (LitString text) -> Text.length text <= maxCharacters
        LValCon _ fields -> all inputBounded fields
        _ -> True
    boundedPower values = case (operation, values) of
        (IntPow, [LValLit (LitInt base), LValLit (LitInt power)])
            | power < 0 -> True
            | power > 256 -> False
            | otherwise -> bitLength base * fromInteger power <= maxBits
        (IntPow, _) -> False
        (StringAppend, [LValLit (LitString left), LValLit (LitString right)]) -> Text.length left + Text.length right <= maxCharacters
        _ -> True
    boundedResult value = case value of
        LValLit (LitInt n) -> bitLength n <= maxBits
        LValLit (LitString text) -> Text.length text <= maxCharacters
        _ -> True
    fromValue value = case value of
        LValLit literal -> Just (LValArg (ALit literal))
        LValCon tag fields -> do
            ctag <- Map.lookup (conName tag) (cmoduleConstructors cmodule)
            atoms <- mapM atom fields
            Just (LValCtor ctag atoms)
        _ -> Nothing
    atom value = case value of
        LValLit literal -> Just (ALit literal)
        LValCon tag []
            | Map.member (conName tag) (cmoduleConstructors cmodule) -> Just (AGlobal (conName tag))
        _ -> Nothing
