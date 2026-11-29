{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE OverloadedStrings #-}

module Evaluation (
    Value (..),
    Neutral (..),
    Closure (..),
    Environment,
    emptyEnvironment,
    evaluate,
    evaluateWeakHeadNormalForm,
    normalize,
    quote,
    areDefinitionallyEqual,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Statement (..), UniverseLevel (..), Visibility (..))
import Data.Char (chr)
import Data.Text (Text)
import qualified Data.Text as Text
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import PatternMatch (compileClauses)
import Substitution (alphaEquivalent, freeVariables, freshIdentifier, patternBindings, statementBindings, substitute)

-- | Lexical environment mapping identifiers to their evaluated values.
type Environment = Map Identifier Value

-- | A closure pairs an un-evaluated expression body with its lexical environment.
data Closure = Closure
    { closureParam :: !Identifier
    , closureBody :: !Expression
    , closureEnv :: Environment
    }
    deriving (Eq, Show)

-- | Semantic values in the domain of interpretation.
data Value
    = VUniverse UniverseLevel
    | VPi !Visibility !Identifier !Value !Closure
    | VLambda !Visibility !Identifier !(Maybe Value) !Closure
    | VCon !Identifier ![(Visibility, Value)]
    | VId !Value !Value !Value
    | VRefl !Value !Value
    | VVoidType
    | VPrimType !PrimType
    | VLit !Literal
    | VPrimOp !PrimOp ![Value]
    | VHole !(Maybe Identifier)
    | VMetaVar !Int
    | VPrimIdentity ![Value]
    | VPrimReflexivity ![Value]
    | VPrimJ ![Value]
    | VPrimAbort ![Value]
    | VNeutral !Neutral
    deriving (Eq, Show)

-- | Neutral terms: computations blocked on an unknown variable or unsolved hole.
data Neutral
    = NVar !Identifier
    | NMetaVar !Int
    | NHole !(Maybe Identifier)
    | NApp !Neutral !Visibility !Value
    | NCase !Neutral ![CaseBranch] !Environment
    | NJ !Value !Value !Value !Value !Value !Neutral
    | NAbort !Value !Neutral
    | NStuck !Value
    | NPrimOp !PrimOp ![Value]
    deriving (Eq, Show)

emptyEnvironment :: Environment
emptyEnvironment = Map.empty

lookupVar :: Identifier -> Environment -> Value
lookupVar ident env =
    case ident of
        Identifier "[]" -> VCon ident []
        Identifier ":" -> VCon ident []
        _ -> case Map.lookup ident env of
            Just val -> val
            Nothing -> VNeutral (NVar ident)

instantiateClosure :: Closure -> Value -> Value
instantiateClosure (Closure param body env) arg =
    evaluate (Map.insert param arg env) body

-- | Evaluation into the semantic value domain.
evaluate :: Environment -> Expression -> Value
evaluate env expression = case expression of
    Variable ident ->
        lookupVar ident env
    Universe n ->
        VUniverse n
    Annotation term _ ->
        evaluate env term
    Let param _ defExpr body ->
        let defVal = evaluate env defExpr
         in evaluate (Map.insert param defVal env) body
    Lambda vis param mType body ->
        VLambda vis param (fmap (evaluate env) mType) (Closure param body env)
    Pi vis param dom codom ->
        VPi vis param (evaluate env dom) (Closure param codom env)
    Application vis fn arg ->
        vApp vis (evaluate env fn) (evaluate env arg)
    Projection term field ->
        vApp Explicit (lookupVar field env) (evaluate env term)
    RecordLiteral name fields ->
        let constructor = lookupVar (Identifier ("mk" <> unIdentifier name)) env
         in foldl (vApp Explicit) constructor (map (evaluate env . snd) fields)
    Literal literal -> VLit literal
    PrimType primitiveType -> VPrimType primitiveType
    PrimOp operation -> VPrimOp operation []
    Tuple [] -> VCon (Identifier "Unit") []
    Tuple [e] -> evaluate env e
    Tuple (e : es) ->
        VCon (Identifier "Pair") [(Explicit, evaluate env e), (Explicit, evaluate env (Tuple es))]
    Case target _ branches ->
        evalCase env (evaluate env target) branches
    Identity ->
        VPrimIdentity []
    Reflexivity ->
        VPrimReflexivity []
    J ->
        VPrimJ []
    VoidType ->
        VVoidType
    Abort ->
        VPrimAbort []
    Hole h ->
        VNeutral (NHole h)
    MetaVar i ->
        VNeutral (NMetaVar i)
    Located _ e ->
        evaluate env e

data MatchResult a
    = Matched a
    | MatchFailed
    | MatchStuck
    deriving (Functor)

evalCase :: Environment -> Value -> [CaseBranch] -> Value
evalCase env targetVal branches =
    case matchBranches env targetVal branches of
        Matched res -> res
        _ -> VNeutral (NCase (case targetVal of VNeutral neu -> neu; other -> NStuck other) branches env)
  where
    matchBranches _ _ [] = MatchFailed
    matchBranches e v (CaseBranch pat rhss wheres : bs) =
        case tryMatch pat v of
            Matched bindings ->
                let eWithBindings = insertBindings e bindings
                    eWithWheres = insertWheres eWithBindings wheres
                 in case evalGuards eWithWheres rhss of
                        Matched res -> Matched res
                        MatchFailed -> matchBranches e v bs
                        MatchStuck -> MatchStuck
            MatchFailed -> matchBranches e v bs
            MatchStuck -> MatchStuck

    insertWheres e [] = e
    insertWheres e (Definition _ name _ defExpr : stmts) =
        insertWheres (Map.insert name (evaluate e defExpr) e) stmts
    insertWheres e (FunctionDefinition _ name mType clauses : stmts) =
        insertWheres (Map.insert name (evaluate e (compileClauses mType clauses)) e) stmts
    insertWheres e (FunctionClause clause : stmts) =
        let name = clauseName clause
         in insertWheres (Map.insert name (evaluate e (compileClauses Nothing [clause])) e) stmts
    insertWheres e (_ : stmts) = insertWheres e stmts

    evalGuards _ [] = MatchFailed
    evalGuards e (GuardedRhs guards body : rest) =
        case allGuardsTrue e guards of
            Matched e' -> Matched (evaluate e' body)
            MatchFailed -> evalGuards e rest
            MatchStuck -> MatchStuck

    allGuardsTrue e [] = Matched e
    allGuardsTrue e (BoolGuard cond : gs) =
        case evaluate e cond of
            VCon (Identifier "True") [] -> allGuardsTrue e gs
            VCon (Identifier "False") [] -> MatchFailed
            _ -> MatchStuck
    allGuardsTrue e (PatGuard pat expr : gs) =
        case tryMatch pat (evaluate e expr) of
            Matched bindings -> allGuardsTrue (insertBindings e bindings) gs
            MatchFailed -> MatchFailed
            MatchStuck -> MatchStuck

    insertBindings env' bindings = foldr (uncurry Map.insert) env' bindings

    tryMatch PatWild _ = Matched []
    tryMatch (PatVar x) v = Matched [(x, v)]
    tryMatch (PatAs x pat) v =
        case tryMatch pat v of
            Matched bindings -> Matched ((x, v) : bindings)
            MatchFailed -> MatchFailed
            MatchStuck -> MatchStuck
    tryMatch (PatLit lit) (VLit vlit)
        | lit == vlit = Matched []
        | otherwise = MatchFailed
    tryMatch (PatLit _) (VNeutral _) = MatchStuck
    tryMatch (PatLit _) _ = MatchFailed
    tryMatch (PatCon (Identifier "[]") []) (VLit (LitString s))
        | Text.null s = Matched []
        | otherwise = MatchFailed
    tryMatch (PatCon (Identifier ":") [pHead, pTail]) (VLit (LitString s)) =
        case Text.uncons s of
            Just (c, rest) ->
                concat <$> zipWithM' tryMatch [pHead, pTail] [VLit (LitChar c), VLit (LitString rest)]
            Nothing -> MatchFailed
    tryMatch (PatCon con pats) val =
        case val of
            VCon c args
                | c == con ->
                    let explicitArgs = [a | (Explicit, a) <- args]
                     in if length explicitArgs == length pats
                            then concat <$> zipWithM' tryMatch pats explicitArgs
                            else MatchFailed
                | otherwise -> MatchFailed
            VNeutral _ -> MatchStuck
            _ -> MatchFailed
    tryMatch (PatTuple []) (VCon (Identifier "Unit") []) = Matched []
    tryMatch (PatTuple []) (VNeutral _) = MatchStuck
    tryMatch (PatTuple []) _ = MatchFailed
    tryMatch (PatTuple [p]) val = tryMatch p val
    tryMatch (PatTuple (p : ps)) val =
        let restPat = case ps of
                [q] -> q
                _ -> PatTuple ps
         in case val of
                VCon (Identifier "Pair") args ->
                    let explicitArgs = [a | (Explicit, a) <- args]
                     in if length explicitArgs == 2
                            then concat <$> zipWithM' tryMatch [p, restPat] explicitArgs
                            else MatchFailed
                VNeutral _ -> MatchStuck
                _ -> MatchFailed
    tryMatch (PatList []) val = tryMatch (PatCon (Identifier "[]") []) val
    tryMatch (PatList (p : ps)) val = tryMatch (PatCon (Identifier ":") [p, PatList ps]) val

    zipWithM' _ [] [] = Matched []
    zipWithM' f (x : xs) (y : ys) =
        case f x y of
            Matched r -> case zipWithM' f xs ys of
                Matched rs -> Matched (r : rs)
                MatchFailed -> MatchFailed
                MatchStuck -> MatchStuck
            MatchFailed -> MatchFailed
            MatchStuck -> MatchStuck
    zipWithM' _ _ _ = MatchFailed

-- | Semantic function application.
vApp :: Visibility -> Value -> Value -> Value
vApp vis fn arg = case fn of
    VLambda _ _ _ clos ->
        instantiateClosure clos arg
    VCon con args ->
        let allArgs = args ++ [(vis, arg)]
         in case fuseListConstructor con allArgs of
                Just packed -> packed
                Nothing -> VCon con allArgs
    VPrimOp operation args ->
        let newArgs = args ++ [arg]
         in if primitiveArity operation == length newArgs
                 then applyPrimOp operation newArgs
                 else VPrimOp operation newArgs
    VPrimJ args ->
        let newArgs = args ++ [arg]
         in case newArgs of
                [a, x, p, d, y, prf] -> evalJ a x p d y prf
                _ -> VPrimJ newArgs
    VPrimIdentity args ->
        let newArgs = args ++ [arg]
         in case newArgs of
                [a, x, y] -> VId a x y
                _ -> VPrimIdentity newArgs
    VPrimReflexivity args ->
        let newArgs = args ++ [arg]
         in case newArgs of
                [a, x] -> VRefl a x
                _ -> VPrimReflexivity newArgs
    VPrimAbort args ->
        let newArgs = args ++ [arg]
         in case newArgs of
                [ty, v] -> evalAbort ty v
                _ -> VPrimAbort newArgs
    VNeutral neu -> VNeutral (NApp neu vis arg)
    other -> VNeutral (NApp (NStuck other) vis arg)

fuseListConstructor :: Identifier -> [(Visibility, Value)] -> Maybe Value
fuseListConstructor (Identifier ":") args =
    case [v | (Explicit, v) <- args] of
        [VLit (LitChar c), VLit (LitString s)] -> Just (VLit (LitString (Text.cons c s)))
        [VLit (LitChar c), VCon (Identifier "[]") tailArgs]
            | null [v | (Explicit, v) <- tailArgs] -> Just (VLit (LitString (Text.singleton c)))
        _ -> Nothing
fuseListConstructor _ _ = Nothing

primitiveArity :: PrimOp -> Int
primitiveArity operation = case operation of
    NatToInt -> 1
    IntNeg -> 1
    FloatNeg -> 1
    CharToInt -> 1
    IntToChar -> 1
    StringLength -> 1
    IntToFloat -> 1
    FloatToInt -> 1
    FloatTruncate -> 1
    IntToString -> 1
    FloatToString -> 1
    CharToString -> 1
    StringToList -> 1
    ListToString -> 1
    FloatSqrt -> 1
    FloatSin -> 1
    FloatCos -> 1
    FloatExp -> 1
    FloatLog -> 1
    IntAdd -> 2
    IntSub -> 2
    IntMul -> 2
    IntDiv -> 2
    IntMod -> 2
    IntPow -> 2
    IntEq -> 2
    IntNeq -> 2
    IntLt -> 2
    IntLe -> 2
    IntGt -> 2
    IntGe -> 2
    BoolEq -> 2
    FloatAdd -> 2
    FloatSub -> 2
    FloatMul -> 2
    FloatDiv -> 2
    FloatEq -> 2
    FloatLt -> 2
    FloatLe -> 2
    FloatGt -> 2
    FloatGe -> 2
    StringAppend -> 2
    StringEq -> 2
    CharEq -> 2
    IntFold -> 4
    StringIndex -> 2
    StringSlice -> 2

applyPrimOp :: PrimOp -> [Value] -> Value
applyPrimOp operation args = case (operation, args) of
    (NatToInt, [natVal]) ->
        case natToInteger natVal of
            Just n -> VLit (LitInt n)
            Nothing -> VPrimOp NatToInt args
    (IntAdd, [VLit (LitInt a), VLit (LitInt b)]) -> VLit (LitInt (a + b))
    (IntSub, [VLit (LitInt a), VLit (LitInt b)]) -> VLit (LitInt (a - b))
    (IntMul, [VLit (LitInt a), VLit (LitInt b)]) -> VLit (LitInt (a * b))
    (IntDiv, [VLit (LitInt a), VLit (LitInt b)]) | b /= 0 -> VLit (LitInt (a `div` b))
    (IntMod, [VLit (LitInt a), VLit (LitInt b)]) | b /= 0 -> VLit (LitInt (a `mod` b))
    (IntPow, [VLit (LitInt a), VLit (LitInt b)]) | b >= 0 -> VLit (LitInt (a ^ b))
    (IntNeg, [VLit (LitInt a)]) -> VLit (LitInt (-a))
    (IntEq, [VLit (LitInt a), VLit (LitInt b)]) -> boolValue (a == b)
    (IntNeq, [VLit (LitInt a), VLit (LitInt b)]) -> boolValue (a /= b)
    (IntLt, [VLit (LitInt a), VLit (LitInt b)]) -> boolValue (a < b)
    (IntLe, [VLit (LitInt a), VLit (LitInt b)]) -> boolValue (a <= b)
    (IntGt, [VLit (LitInt a), VLit (LitInt b)]) -> boolValue (a > b)
    (IntGe, [VLit (LitInt a), VLit (LitInt b)]) -> boolValue (a >= b)
    (IntFold, [_ty, VLit (LitInt n), z, step]) ->
        let go i acc
                | i >= n = acc
                | otherwise = go (i + 1) (vApp Explicit (vApp Explicit step (VLit (LitInt i))) acc)
         in if n <= 0 then z else go 0 z
    (BoolEq, [VCon (Identifier "True") [], VCon (Identifier "True") []]) -> boolValue True
    (BoolEq, [VCon (Identifier "False") [], VCon (Identifier "False") []]) -> boolValue True
    (BoolEq, [VCon (Identifier "True") [], VCon (Identifier "False") []]) -> boolValue False
    (BoolEq, [VCon (Identifier "False") [], VCon (Identifier "True") []]) -> boolValue False
    (FloatAdd, [VLit (LitFloat a), VLit (LitFloat b)]) -> VLit (LitFloat (a + b))
    (FloatSub, [VLit (LitFloat a), VLit (LitFloat b)]) -> VLit (LitFloat (a - b))
    (FloatMul, [VLit (LitFloat a), VLit (LitFloat b)]) -> VLit (LitFloat (a * b))
    (FloatDiv, [VLit (LitFloat a), VLit (LitFloat b)]) -> VLit (LitFloat (a / b))
    (FloatNeg, [VLit (LitFloat a)]) -> VLit (LitFloat (-a))
    (FloatEq, [VLit (LitFloat a), VLit (LitFloat b)]) -> boolValue (a == b)
    (FloatLt, [VLit (LitFloat a), VLit (LitFloat b)]) -> boolValue (a < b)
    (FloatLe, [VLit (LitFloat a), VLit (LitFloat b)]) -> boolValue (a <= b)
    (FloatGt, [VLit (LitFloat a), VLit (LitFloat b)]) -> boolValue (a > b)
    (FloatGe, [VLit (LitFloat a), VLit (LitFloat b)]) -> boolValue (a >= b)
    (FloatSqrt, [VLit (LitFloat a)]) -> VLit (LitFloat (sqrt a))
    (FloatSin, [VLit (LitFloat a)]) -> VLit (LitFloat (sin a))
    (FloatCos, [VLit (LitFloat a)]) -> VLit (LitFloat (cos a))
    (FloatExp, [VLit (LitFloat a)]) -> VLit (LitFloat (exp a))
    (FloatLog, [VLit (LitFloat a)]) -> VLit (LitFloat (log a))
    (StringAppend, [VLit (LitString a), VLit (LitString b)]) -> VLit (LitString (a <> b))
    (StringEq, [VLit (LitString a), VLit (LitString b)]) -> boolValue (a == b)
    (StringIndex, [str, VLit (LitInt idx)])
        | Just s <- valueToText str ->
            if idx >= 0 && idx < fromIntegral (Text.length s)
                then VCon (Identifier "Just") [(Implicit, VPrimType PTChar), (Explicit, VLit (LitChar (Text.index s (fromInteger idx))))]
                else VCon (Identifier "Nothing") [(Implicit, VPrimType PTChar)]
    (StringSlice, [str, VLit (LitInt start)])
        | Just s <- valueToText str ->
            VLit (LitString (Text.drop (fromInteger (max 0 start)) s))
    (CharEq, [VLit (LitChar a), VLit (LitChar b)]) -> boolValue (a == b)
    (IntToFloat, [VLit (LitInt a)]) -> VLit (LitFloat (fromInteger a))
    (FloatToInt, [VLit (LitFloat a)]) | not (isNaN a || isInfinite a) -> VLit (LitInt (round a))
    (FloatTruncate, [VLit (LitFloat a)]) | not (isNaN a || isInfinite a) -> VLit (LitInt (truncate a))
    (IntToString, [VLit (LitInt n)]) -> VLit (LitString (Text.pack (show n)))
    (FloatToString, [VLit (LitFloat n)]) -> VLit (LitString (Text.pack (show n)))
    (CharToString, [VLit (LitChar c)]) -> VLit (LitString (Text.singleton c))
    (StringLength, [VLit (LitString s)]) -> VLit (LitInt (fromIntegral (Text.length s)))
    (CharToInt, [VLit (LitChar c)]) -> VLit (LitInt (fromIntegral (fromEnum c)))
    (IntToChar, [VLit (LitInt n)]) | n >= 0 && n <= 0x10FFFF -> VLit (LitChar (chr (fromInteger n)))
    (StringToList, [VLit (LitString s)]) -> textToList s
    (ListToString, [str])
        | Just s <- valueToText str -> VLit (LitString s)
    _ -> VPrimOp operation args
  where
    boolValue True = VCon (Identifier "True") []
    boolValue False = VCon (Identifier "False") []
    natToInteger (VCon (Identifier "Zero") []) = Just 0
    natToInteger (VCon (Identifier "Succ") natArgs) =
        case [v | (Explicit, v) <- natArgs] of
            [n] -> (+ 1) <$> natToInteger n
            _ -> Nothing
    natToInteger _ = Nothing
    textToList = Text.foldr (\c rest -> VCon (Identifier ":") [(Explicit, VLit (LitChar c)), (Explicit, rest)]) (VCon (Identifier "[]") []) 
    valueToText (VLit (LitString s)) = Just s
    valueToText (VCon (Identifier "[]") _) = Just Text.empty
    valueToText (VCon (Identifier ":") constructorArgs) =
        case [v | (Explicit, v) <- constructorArgs] of
            [VLit (LitChar c), rest] -> Text.cons c <$> valueToText rest
            _ -> Nothing
    valueToText _ = Nothing

evalJ :: Value -> Value -> Value -> Value -> Value -> Value -> Value
evalJ _ _ _ baseCaseD _ (VRefl _ _) = baseCaseD
evalJ typeA x motiveP baseCaseD y proof =
    VNeutral (NJ typeA x motiveP baseCaseD y (NStuck proof))

evalAbort :: Value -> Value -> Value
evalAbort ty v = VNeutral (NAbort ty (NStuck v))

-- | Quotation: convert a semantic value back to an expression.
quote :: Set Identifier -> Value -> Expression
quote usedVars val = case val of
    VUniverse lvl -> Universe lvl
    VPi vis param dom clos@(Closure _ body cenv) ->
        let captureVars = Set.union usedVars (environmentFreeVariables cenv)
            used' = Set.union captureVars (freeVariables body)
            param' = if Set.member param captureVars then freshIdentifier param used' else param
            usedNext = Set.insert param' usedVars
         in Pi vis param' (quote usedVars dom) (quote usedNext (instantiateClosure clos (VNeutral (NVar param'))))
    VLambda vis param mType clos@(Closure _ body cenv) ->
        let captureVars = Set.union usedVars (environmentFreeVariables cenv)
            used' = Set.union captureVars (freeVariables body)
            param' = if Set.member param captureVars then freshIdentifier param used' else param
            usedNext = Set.insert param' usedVars
         in Lambda vis param' (fmap (quote usedVars) mType) (quote usedNext (instantiateClosure clos (VNeutral (NVar param'))))
    VCon con args ->
        foldl (\acc (vis, a) -> Application vis acc (quote usedVars a)) (Variable con) args
    VId a x y ->
        Application Explicit
            (Application Explicit
                (Application Explicit Identity (quote usedVars a))
                (quote usedVars x))
            (quote usedVars y)
    VRefl a x ->
        Application Explicit
            (Application Explicit Reflexivity (quote usedVars a))
            (quote usedVars x)
    VPrimJ args ->
        foldl (Application Explicit) J (map (quote usedVars) args)
    VPrimAbort args ->
        foldl (Application Explicit) Abort (map (quote usedVars) args)
    VPrimIdentity args ->
        foldl (Application Explicit) Identity (map (quote usedVars) args)
    VPrimReflexivity args ->
        foldl (Application Explicit) Reflexivity (map (quote usedVars) args)
    VPrimOp operation args ->
        foldl (Application Explicit) (PrimOp operation) (map (quote usedVars) args)
    VLit lit -> Literal lit
    VPrimType pt -> PrimType pt
    VVoidType -> VoidType
    VNeutral neu -> quoteNeutral usedVars neu
    VMetaVar _ -> Hole Nothing
    VHole _ -> Hole Nothing

quoteNeutral :: Set Identifier -> Neutral -> Expression
quoteNeutral usedVars neutralTerm = case neutralTerm of
    NVar x -> Variable x
    NMetaVar i -> MetaVar i
    NHole _ -> Hole Nothing
    NApp neu vis arg ->
        Application vis (quoteNeutral usedVars neu) (quote usedVars arg)
    NCase target branches env ->
        let shell = Case (Hole Nothing) Nothing branches
            branchVars = freeVariables shell
            binders = Set.fromList (concatMap branchBinders branches)
            needed =
                [ (name, quote usedVars value)
                | (name, value) <- Map.toList env
                , Set.member name branchVars
                , not (isSelfBinding name value)
                , not (isRecursiveDefinition name value)
                ]
            avoid = Set.unions (usedVars : branchVars : binders : Map.keysSet env : map (freeVariables . snd) needed)
            (_, placeholders) = foldl pickPlaceholder (avoid, []) needed
            pickPlaceholder (used, acc) (name, replacement) =
                let placeholder = freshIdentifier (Identifier "_env") used
                 in (Set.insert placeholder used, (name, placeholder, replacement) : acc)
            renamed = foldl (\acc (name, placeholder, _) -> substitute name (Variable placeholder) acc) shell placeholders
            closed = foldl (\acc (_, placeholder, replacement) -> substitute placeholder replacement acc) renamed placeholders
         in case closed of
                Case _ ann branches' -> Case (quoteNeutral usedVars target) ann branches'
                other -> other
    NJ a x p d y prf ->
        foldl (Application Explicit) J
            [ quote usedVars a
            , quote usedVars x
            , quote usedVars p
            , quote usedVars d
            , quote usedVars y
            , quoteNeutral usedVars prf
            ]
    NAbort ty v ->
        Application Explicit (Application Explicit Abort (quote usedVars ty)) (quoteNeutral usedVars v)
    NStuck v -> quote usedVars v
    NPrimOp operation args -> foldl (Application Explicit) (PrimOp operation) (map (quote usedVars) args)

isSelfBinding :: Identifier -> Value -> Bool
isSelfBinding name value = case value of
    VNeutral (NVar other) -> other == name
    _ -> False

isRecursiveDefinition :: Identifier -> Value -> Bool
isRecursiveDefinition name value = case value of
    VLambda _ param _ (Closure closureParameter body closureEnvironment) ->
        case Map.lookup name closureEnvironment of
            Just (VLambda _ param' _ (Closure closureParameter' body' _)) ->
                param == param' && closureParameter == closureParameter' && body == body'
            _ -> False
    _ -> False

branchBinders :: CaseBranch -> [Identifier]
branchBinders (CaseBranch pat rhss wheres) =
    patternBindings pat
        ++ concat [patternBindings guardPattern | GuardedRhs guards _ <- rhss, PatGuard guardPattern _ <- guards]
        ++ concatMap statementBindings wheres

environmentFreeVariables :: Environment -> Set Identifier
environmentFreeVariables env =
    Set.union (Map.keysSet env) (Set.unions (map valueFreeVariables (Map.elems env)))

valueFreeVariables :: Value -> Set Identifier
valueFreeVariables value = case value of
    VPi _ _ domain closure ->
        Set.union (valueFreeVariables domain) (closureFreeVariables closure)
    VLambda _ _ maybeType closure ->
        Set.union (maybe Set.empty valueFreeVariables maybeType) (closureFreeVariables closure)
    VCon _ args -> Set.unions (map (valueFreeVariables . snd) args)
    VId ty x y -> Set.unions (map valueFreeVariables [ty, x, y])
    VRefl ty x -> Set.union (valueFreeVariables ty) (valueFreeVariables x)
    VPrimOp _ args -> Set.unions (map valueFreeVariables args)
    VPrimIdentity args -> Set.unions (map valueFreeVariables args)
    VPrimReflexivity args -> Set.unions (map valueFreeVariables args)
    VPrimJ args -> Set.unions (map valueFreeVariables args)
    VPrimAbort args -> Set.unions (map valueFreeVariables args)
    VNeutral neutral -> neutralFreeVariables neutral
    _ -> Set.empty

closureFreeVariables :: Closure -> Set Identifier
closureFreeVariables (Closure param body env) =
    Set.union (Set.delete param (freeVariables body)) (Map.keysSet env)

neutralFreeVariables :: Neutral -> Set Identifier
neutralFreeVariables neutral = case neutral of
    NVar name -> Set.singleton name
    NMetaVar _ -> Set.empty
    NHole _ -> Set.empty
    NApp function _ argument ->
        Set.union (neutralFreeVariables function) (valueFreeVariables argument)
    NJ ty x motive base y proof ->
        Set.unions (map valueFreeVariables [ty, x, motive, base, y])
            `Set.union` neutralFreeVariables proof
    NAbort ty value ->
        Set.union (valueFreeVariables ty) (neutralFreeVariables value)
    NStuck value -> valueFreeVariables value
    NPrimOp _ args -> Set.unions (map valueFreeVariables args)
    NCase target branches env ->
        Set.unions
            [ neutralFreeVariables target
            , freeVariables (Case (Hole Nothing) Nothing branches)
            , Map.keysSet env
            , Set.unions (map valueFreeVariables (Map.elems env))
            ]

-- | Evaluates an expression to weak head normal form.
evaluateWeakHeadNormalForm :: Environment -> Expression -> Expression
evaluateWeakHeadNormalForm env expr =
    quote (Map.keysSet env `Set.union` freeVariables expr) (evaluate env expr)

-- | Fully normalizes an expression (evaluates under binders).
normalize :: Environment -> Expression -> Expression
normalize env expr =
    quote (Map.keysSet env `Set.union` freeVariables expr) (evaluate env expr)

-- | Definitional equality check with semantic eta-conversion.
areDefinitionallyEqual :: Environment -> Expression -> Expression -> Bool
areDefinitionallyEqual env e1 e2 =
    let v1 = evaluate env e1
        v2 = evaluate env e2
        usedVars =
            Map.keysSet env
                `Set.union` freeVariables e1
                `Set.union` freeVariables e2
     in equalVal usedVars v1 v2

equalVal :: Set Identifier -> Value -> Value -> Bool
equalVal usedVars v1 v2 = case (v1, v2) of
    (VUniverse i, VUniverse j) -> i == j
    (VVoidType, VVoidType) -> True
    (VPrimType t1, VPrimType t2) -> t1 == t2
    (VLit (LitFloat a), VLit (LitFloat b)) -> (isNaN a && isNaN b) || a == b
    (VLit (LitString s), VCon (Identifier "[]") args)
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VCon (Identifier "[]") args, VLit (LitString s))
        | null [v | (Explicit, v) <- args] -> Text.null s
    (VLit (LitString s), VCon (Identifier ":") args) -> equalPackedCons usedVars s args
    (VCon (Identifier ":") args, VLit (LitString s)) -> equalPackedCons usedVars s args
    (VLit l1, VLit l2) -> l1 == l2
    (VCon c1 args1, VCon c2 args2) ->
        c1 == c2
            && length args1 == length args2
            && and [vis1 == vis2 && equalVal usedVars a1 a2 | ((vis1, a1), (vis2, a2)) <- zip args1 args2]
    (VPrimOp o1 a1, VPrimOp o2 a2) -> o1 == o2 && equalValList usedVars a1 a2
    (VId a1 x1 y1, VId a2 x2 y2) ->
        equalVal usedVars a1 a2 && equalVal usedVars x1 x2 && equalVal usedVars y1 y2
    (VRefl a1 x1, VRefl a2 x2) ->
        equalVal usedVars a1 a2 && equalVal usedVars x1 x2
    (VLambda vis1 param1 ty1 clos1, VLambda vis2 param2 ty2 clos2) ->
        vis1 == vis2
            && maybeEqual (equalVal usedVars) ty1 ty2
            && equalClosure usedVars param1 clos1 param2 clos2
    (VPi vis1 param1 dom1 clos1, VPi vis2 param2 dom2 clos2) ->
        vis1 == vis2
            && equalVal usedVars dom1 dom2
            && equalClosure usedVars param1 clos1 param2 clos2
    (VPrimIdentity args1, VPrimIdentity args2) ->
        equalValList usedVars args1 args2
    (VPrimReflexivity args1, VPrimReflexivity args2) ->
        equalValList usedVars args1 args2
    (VPrimJ args1, VPrimJ args2) ->
        equalValList usedVars args1 args2
    (VPrimAbort args1, VPrimAbort args2) ->
        equalValList usedVars args1 args2
    (VNeutral n1, VNeutral n2) -> equalNeutral usedVars n1 n2
    _ -> False

maybeEqual :: (a -> b -> Bool) -> Maybe a -> Maybe b -> Bool
maybeEqual _ Nothing Nothing = True
maybeEqual eq (Just x) (Just y) = eq x y
maybeEqual _ _ _ = False

equalClosure :: Set Identifier -> Identifier -> Closure -> Identifier -> Closure -> Bool
equalClosure usedVars param1 clos1@(Closure _ body1 env1) param2 clos2@(Closure _ body2 env2) =
    let usedVars' =
            Set.unions
                [ usedVars
                , Set.singleton param1
                , Set.singleton param2
                , Map.keysSet env1
                , Map.keysSet env2
                , freeVariables body1
                , freeVariables body2
                , environmentFreeVariables env1
                , environmentFreeVariables env2
                ]
        fresh = freshIdentifier (Identifier "x") usedVars'
        argument = VNeutral (NVar fresh)
     in equalVal (Set.insert fresh usedVars') (instantiateClosure clos1 argument) (instantiateClosure clos2 argument)

equalNeutral :: Set Identifier -> Neutral -> Neutral -> Bool
equalNeutral _ (NVar x) (NVar y) = x == y
equalNeutral _ (NMetaVar i) (NMetaVar j) = i == j
equalNeutral _ (NHole x) (NHole y) = x == y
equalNeutral usedVars (NApp f1 vis1 a1) (NApp f2 vis2 a2) =
    vis1 == vis2 && equalNeutral usedVars f1 f2 && equalVal usedVars a1 a2
equalNeutral usedVars (NJ a1 x1 p1 d1 y1 prf1) (NJ a2 x2 p2 d2 y2 prf2) =
    and [ equalVal usedVars a1 a2
        , equalVal usedVars x1 x2
        , equalVal usedVars p1 p2
        , equalVal usedVars d1 d2
        , equalVal usedVars y1 y2
        , equalNeutral usedVars prf1 prf2
        ]
equalNeutral usedVars (NAbort t1 v1) (NAbort t2 v2) =
    equalVal usedVars t1 t2 && equalNeutral usedVars v1 v2
equalNeutral usedVars (NStuck x) (NStuck y) = equalVal usedVars x y
equalNeutral usedVars (NPrimOp o1 as1) (NPrimOp o2 as2) =
    o1 == o2 && equalValList usedVars as1 as2
equalNeutral usedVars c1@(NCase t1 _ _) c2@(NCase t2 _ _) =
    equalNeutral usedVars t1 t2 && alphaEquivalent (quoteNeutral usedVars c1) (quoteNeutral usedVars c2)
equalNeutral _ _ _ = False

equalPackedCons :: Set Identifier -> Text -> [(Visibility, Value)] -> Bool
equalPackedCons usedVars s args =
    case (Text.uncons s, [v | (Explicit, v) <- args]) of
        (Just (c, rest), [headVal, tailVal]) ->
            equalVal usedVars (VLit (LitChar c)) headVal
                && equalVal usedVars (VLit (LitString rest)) tailVal
        _ -> False

equalValList :: Set Identifier -> [Value] -> [Value] -> Bool
equalValList _ [] [] = True
equalValList usedVars (a : as) (b : bs) =
    equalVal usedVars a b && equalValList usedVars as bs
equalValList _ _ _ = False
