{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

module TypeChecker.UniformParameters
    ( uniformPrefixCount
    ) where

import AST (Expression, Identifier, Visibility)
import qualified AST
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Evaluation (areDefinitionallyEqual)
import Substitution (freeVariables, freshLocalIdentifier, substitute)
import TypeChecker.Meta (stripLocated, unfoldApp)
import TypeChecker.Types (Context (..), DataInfo (..), extendContextType, typeConstructorContext, weakHeadNormalType)

-- | how many leading parameters of a datatype every constructor repeats
-- unchanged in its result. a parameter after the first one that a
-- constructor changes is an index in the core, not a parameter.
uniformPrefixCount :: Context -> Identifier -> DataInfo -> Int
uniformPrefixCount context dataName info =
    let params = dataParams info
        paramCount = length params
     in if paramCount == 0
            then 0
            else foldl min paramCount [constructorPrefix context dataName params conType | (conName, _) <- dataConstructors info, Just conType <- [Map.lookup conName (contextTypes context)]]

-- | how many leading parameters one constructor type repeats unchanged as the
-- leading arguments of its result.
constructorPrefix :: Context -> Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> Int
constructorPrefix context dataName params conType =
    let used0 =
            Set.unions
                ( Map.keysSet (contextTypes context)
                    : freeVariables conType
                    : Set.fromList [p | (_, p, _) <- params]
                    : [freeVariables dom | (_, _, dom) <- params]
                )
        (resCtx, peeledBinders, returnExpr) = peelBinders context used0 [] conType
        (headExpr, returnArgPairs) = unfoldApp (weakHeadNormalType (typeConstructorContext resCtx) returnExpr)
        returnArgs = map snd returnArgPairs
     in if headExpr /= AST.Variable dataName || length returnArgs < length params
            then 0
            else matchingPrefix resCtx 0 [] params peeledBinders returnArgs
  where
    peelBinders ctx used acc expr = case weakHeadNormalType ctx expr of
        AST.Pi _ binder domain codomain ->
            let fresh = freshLocalIdentifier (if binder == AST.Identifier "_" then AST.Identifier "_p" else binder) used
                used' = Set.insert fresh used
                codomain' = if binder == fresh then codomain else substitute binder (AST.Variable fresh) codomain
                ctx' = extendContextType fresh domain ctx
             in peelBinders ctx' used' (acc ++ [(fresh, domain)]) codomain'
        other -> (ctx, acc, other)

    matchingPrefix resCtx count renamings (param : restParams) (binder : restBinders) (retArg : restArgs) =
        let (_, paramName, paramDomain) = param
            (binderName, binderDomain) = binder
            expectedDomain = foldl (\e (old, new) -> substitute old (AST.Variable new) e) paramDomain renamings
            domainOk = areDefinitionallyEqual (contextEnv (typeConstructorContext resCtx)) expectedDomain binderDomain
            argOk = stripLocated (weakHeadNormalType (typeConstructorContext resCtx) retArg) == AST.Variable binderName
         in if domainOk && argOk
                then matchingPrefix resCtx (count + 1) (renamings ++ [(paramName, binderName)]) restParams restBinders restArgs
                else count
    matchingPrefix _ count _ _ _ _ = count
