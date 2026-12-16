{-# LANGUAGE OverloadedStrings #-}

-- | The untrusted adapter from surface expressions into 'Core.Syntax'.
--
-- It accepts fully elaborated expressions only: annotations were already
-- checked by the elaborator, so they have no role in Core and are dropped.
-- Forms the kernel cannot check (dependent elimination, unsolved holes and
-- metas, records, tuples, non-fixed universes) are rejected explicitly instead
-- of being partially accepted.
module Core.Lower
    ( LowerError (..)
    , lowerTerm
    , lowerContextTerm
    , lowerCheckedTerm
    , lowerGlobalEnv
    , lowerDataDeclarations
    ) where

import AST (CaseBranch (..), Expression, GuardedRhs (..), Identifier, Pattern (..), PrimType (..), UniverseLevel (..), Visibility (..))
import qualified AST
import Core.Syntax (DataDecl (..), GlobalEnv (..), Term)
import qualified Core.Syntax as Core
import Control.Monad (unless)
import Data.List (elemIndex, sort)
import Data.Maybe (isJust)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Substitution (freeVariables, freshIdentifier, substitute)
import TypeChecker.Types (Context (..), DataInfo (..), emptyContext, extendContextDefinition, extendContextType, weakHeadNormalType)

data LowerError
    = UnsupportedExpression !Expression
    | UnsupportedUniverse !UniverseLevel
    | MissingLambdaDomain !Identifier
    | MissingLetType !Identifier
    | MissingConstructorType !Identifier !Identifier
    | AmbiguousConstructorOwner !Identifier ![Identifier]
    | AmbiguousGlobalReference !Identifier
    | MissingCaseTargetType !Identifier
    | MissingCaseMotive !Expression
    | UnsupportedCaseTarget !Expression
    | UnsupportedDependentCase !Expression
    | UnsupportedCaseBranch !CaseBranch
    | CaseConstructorMismatch !Identifier !Identifier
    | UnsupportedConstructorBinders !Identifier
    | UnsupportedCaseIndex !Expression
    | ShadowedCaseIndex !Identifier
    | UnsupportedReflBranches ![CaseBranch]
    deriving (Eq, Show)

-- | Lower under a local scope listed innermost first. Free names are
-- definitions.
lowerTerm :: [Identifier] -> Expression -> Either LowerError Term
lowerTerm = lowerWith (Right . Core.DefinitionRef)

-- | Lowers a type-oriented expression of a checked context: free names that
-- are datatypes become datatype references, constructors become references
-- qualified by their owner, and everything else is a definition. A name that is
-- both a datatype and a constructor (@Pair@, @Unit@) resolves to the datatype.
-- Telling a same-spelled constructor value in a dependent index apart needs
-- resolved-reference tags from the elaborator, which this untagged helper
-- cannot infer.
lowerContextTerm :: Context -> [Identifier] -> Expression -> Either LowerError Term
lowerContextTerm context locals expression = do
    resolve <- contextResolver context
    lowerWith (Right . resolve) locals expression

contextResolver :: Context -> Either LowerError (Identifier -> Core.GlobalRef)
contextResolver context = do
    let declared = Map.difference (contextData context) (contextData emptyContext)
        owners = Map.fromListWith (++) [(constructor, [owner]) | (owner, info) <- Map.toList declared, (constructor, _) <- dataConstructors info]
    mapM_
        (\(constructor, many) -> Left (AmbiguousConstructorOwner constructor (sort many)))
        (take 1 [(constructor, many) | (constructor, many) <- Map.toAscList owners, length many > 1])
    let dataNames = Map.keysSet declared
    pure $ \name ->
        if Set.member name dataNames
            then Core.DataRef name
            else case Map.lookup name owners of
                Just [owner] -> Core.ConstructorRef owner name
                _ -> Core.DefinitionRef name

lowerWith :: (Identifier -> Either LowerError Core.GlobalRef) -> [Identifier] -> Expression -> Either LowerError Term
lowerWith resolve = go
  where
    go locals expression = case expression of
        AST.Variable name -> case elemIndex name locals of
            Just index -> Right (Core.Bound index)
            Nothing -> Core.Global <$> resolve name
        AST.Universe (UFixed level) -> Right (Core.Sort level)
        AST.Universe level -> Left (UnsupportedUniverse level)
        AST.Lambda visibility name (Just domain) body ->
            Core.Lambda visibility <$> go locals domain <*> go (name : locals) body
        AST.Lambda _ name Nothing _ -> Left (MissingLambdaDomain name)
        AST.Application visibility function argument ->
            Core.Application visibility <$> go locals function <*> go locals argument
        AST.Pi visibility name domain codomain ->
            Core.Pi visibility <$> go locals domain <*> go (name : locals) codomain
        AST.Let name (Just annotation) value body ->
            Core.Let <$> go locals annotation <*> go locals value <*> go (name : locals) body
        AST.Let name Nothing _ _ -> Left (MissingLetType name)
        AST.Literal literal -> Right (Core.Literal literal)
        AST.PrimType primitive -> Right (Core.PrimitiveType primitive)
        AST.PrimOp operation -> Right (Core.PrimitiveOp operation)
        AST.Identity -> Right Core.Identity
        AST.Reflexivity -> Right Core.Reflexivity
        AST.J -> Right Core.J
        AST.VoidType -> Right Core.Void
        AST.Abort -> Right Core.Abort
        AST.Located _ inner -> go locals inner
        AST.Annotation term _ -> go locals term
        AST.Case {} -> Left (UnsupportedExpression expression)
        AST.Hole _ -> Left (UnsupportedExpression expression)
        AST.MetaVar _ -> Left (UnsupportedExpression expression)
        AST.Projection {} -> Left (UnsupportedExpression expression)
        AST.RecordLiteral {} -> Left (UnsupportedExpression expression)
        AST.Tuple _ -> Left (UnsupportedExpression expression)

lowerGlobalEnv :: Map Identifier Expression -> Map Identifier Expression -> Either LowerError GlobalEnv
lowerGlobalEnv types definitions =
    (\loweredTypes loweredDefinitions -> GlobalEnv loweredTypes loweredDefinitions Map.empty Map.empty)
        <$> traverse (lowerTerm []) types
        <*> traverse (lowerTerm []) definitions

-- | The data declarations of a checked context. A datatype's type is rebuilt
-- from its parameters and universe (which already carries the indices), because
-- @contextTypes@ holds one entry per spelling and a constructor named like its
-- datatype overwrites it. Constructor types come from @contextTypes@. Builtin
-- data (@Void@) is a kernel constant, so it is not a declaration.
lowerDataDeclarations :: Context -> Either LowerError (Map Identifier DataDecl)
lowerDataDeclarations context =
    traverse lowerDeclaration (Map.mapWithKey (,) (Map.difference (contextData context) (contextData emptyContext)))
  where
    lowerDeclaration (name, info) = do
        let surfaceType = foldr (\(visibility, parameter, domain) codomain -> AST.Pi visibility parameter domain codomain) (dataUniverse info) (dataParams info)
        dataType <- lowerContextTerm context [] surfaceType
        constructors <-
            traverse
                ( \(constructor, _) ->
                    (,) constructor <$> maybe (Left (MissingConstructorType name constructor)) (lowerContextTerm context []) (Map.lookup constructor (contextTypes context))
                )
                (dataConstructors info)
        pure (DataDecl dataType (length (dataParams info)) (Map.fromList constructors))

-- | Lowers an elaborated value, tracking lambda and let locals. Types are
-- lowered type-orientedly. It also understands one limited @Case@ shape: an
-- explicit motive over a variable of a datatype with concrete parameters and
-- indices that are distinct bound variables (flat constructor patterns of
-- plain variables; hidden constructor binders become Core branch binders and
-- index variables are refined to the constructor's indices in each branch), or
-- of a primitive or String type (literal patterns and a wildcard default). All
-- branches are unconditional.
-- A free name that is both a datatype and a constructor is rejected instead of
-- guessed. The result is untrusted: Core checks it independently.
lowerCheckedTerm :: Context -> [Identifier] -> Expression -> Either LowerError Term
lowerCheckedTerm context0 locals0 expression0 = do
    resolve <- contextResolver context0
    let declared = Map.difference (contextData context0) (contextData emptyContext)
        constructorSpellings = Set.fromList [constructor | info <- Map.elems declared, (constructor, _) <- dataConstructors info]
        resolveValue name
            | Map.member name declared && Set.member name constructorSpellings = Left (AmbiguousGlobalReference name)
            | otherwise = Right (resolve name)
        typeTerm context locals = lowerContextTerm context locals
        go context locals expression = case expression of
            AST.Variable name -> case elemIndex name locals of
                Just index -> Right (Core.Bound index)
                Nothing -> Core.Global <$> resolveValue name
            AST.Lambda visibility name (Just domain) body ->
                Core.Lambda visibility <$> typeTerm context locals domain <*> go (extendContextType name domain context) (name : locals) body
            AST.Lambda _ name Nothing _ -> Left (MissingLambdaDomain name)
            AST.Application visibility function argument ->
                Core.Application visibility <$> go context locals function <*> go context locals argument
            AST.Let name (Just annotation) value body ->
                Core.Let <$> typeTerm context locals annotation <*> go context locals value <*> go (extendContextDefinition name annotation value context) (name : locals) body
            AST.Let name Nothing _ _ -> Left (MissingLetType name)
            AST.Located _ inner -> go context locals inner
            AST.Annotation term _ -> go context locals term
            AST.Case target motive branches -> lowerCase context locals expression target motive branches
            _ -> lowerContextTerm context locals expression
        lowerCase context locals expression target motive branches = do
            targetName <- case stripLocations target of
                AST.Variable name -> Right name
                _ -> Left (UnsupportedCaseTarget target)
            (motiveName, motiveResult) <- maybe (Left (MissingCaseMotive expression)) Right motive
            targetType <- maybe (Left (MissingCaseTargetType targetName)) Right (Map.lookup targetName (contextTypes context))
            let (headType, typeArguments) = applicationSpine (weakHeadNormalType context targetType)
                loweredMotiveResult = typeTerm context (motiveName : locals) motiveResult
                -- Evaluation drops the visibility of identity applications, so the
                -- declared type is checked as well.
                declaredVisibilities = case visibleSpine targetType of
                    (AST.Identity, arguments) -> all ((== Explicit) . fst) arguments
                    _ -> True
                identitySpine = case visibleSpine (weakHeadNormalType context targetType) of
                    (AST.Identity, [(Explicit, typeA), (Explicit, left), (Explicit, right)]) | declaredVisibilities -> Just (typeA, left, right)
                    _ -> Nothing
                scrutinee = go context locals target
            if isJust identitySpine
                then maybe (Left (UnsupportedCaseTarget target)) (\spine -> lowerRefl context locals targetName motiveName motiveResult spine branches target) identitySpine
            else if literalType headType typeArguments
                then do
                    loweredType <- typeTerm context locals (weakHeadNormalType context targetType)
                    alternatives <- mapM (literalAlternative context locals target) branches
                    Core.Case <$> scrutinee <*> (Core.Lambda AST.Explicit loweredType <$> loweredMotiveResult) <*> pure alternatives
                else case headType of
                    AST.Variable dataName | Just info <- Map.lookup dataName declared -> do
                        let parameterCount = length (dataParams info)
                            (parameterArguments, indexArguments) = splitAt parameterCount typeArguments
                        unless (length typeArguments == parameterCount + length (dataIndices info)) (Left (UnsupportedDependentCase expression))
                        indexSources <- indexVariables (Set.fromList (contextLocals context ++ locals)) indexArguments
                        let used = Set.unions [Set.fromList (contextLocals context ++ locals), Set.fromList [motiveName, targetName], freeVariables motiveResult, Set.unions (map freeVariables typeArguments)]
                            (indexNames, _) = foldl (\(names, taken) (_, binder, _) -> let name = freshIdentifier (if binder == AST.Identifier "_" then AST.Identifier "index" else binder) taken in (names ++ [name], Set.insert name taken)) ([], used) (dataIndices info)
                            indexBinders = zip3 [visibility | (visibility, _, _) <- dataIndices info] indexNames (indexDomains info parameterArguments indexNames)
                            family = foldl (\function (visibility, argument) -> AST.Application visibility function argument) (AST.Variable dataName) (zip ([visibility | (visibility, _, _) <- dataParams info] ++ [visibility | (visibility, _, _) <- dataIndices info]) (parameterArguments ++ map AST.Variable indexNames))
                            -- A source index named like the motive binder is shadowed by it in the motive
                            -- result, so only the other indices are generalized.
                            generalized = foldl (\body (source, name) -> substitute source (AST.Variable name) body) (if motiveName == targetName then motiveResult else substitute targetName (AST.Variable motiveName) motiveResult) [(source, name) | (source, name) <- zip indexSources indexNames, source /= motiveName]
                            motiveExpression = foldr (\(visibility, name, domain) body -> AST.Lambda visibility name (Just domain) body) (AST.Lambda AST.Explicit motiveName (Just family) generalized) indexBinders
                        loweredMotive <- typeTerm context locals motiveExpression
                        alternatives <- mapM (constructorAlternative context locals dataName info parameterArguments indexSources) branches
                        Core.Case <$> scrutinee <*> pure loweredMotive <*> pure alternatives
                    _ -> Left (UnsupportedCaseTarget (weakHeadNormalType context targetType))
        lowerRefl context locals targetName motiveName motiveResult (typeA, left, right) branches target = do
            let bound = Set.fromList (contextLocals context ++ locals)
                used = Set.unions [bound, Set.fromList [targetName, motiveName], freeVariables motiveResult, freeVariables typeA, freeVariables left, freeVariables right]
                rightName = freshIdentifier (AST.Identifier "right") used
                rightSource = case stripLocations right of
                    AST.Variable name | Set.member name bound -> Just name
                    _ -> Nothing
                identityOf endpoint = AST.Application Explicit (AST.Application Explicit (AST.Application Explicit AST.Identity typeA) left) endpoint
                targetAbstracted = if motiveName == targetName then motiveResult else substitute targetName (AST.Variable motiveName) motiveResult
                generalized = case rightSource of
                    Just name | name /= motiveName -> substitute name (AST.Variable rightName) targetAbstracted
                    _ -> targetAbstracted
                motiveExpression = AST.Lambda Explicit rightName (Just typeA) (AST.Lambda Explicit motiveName (Just (identityOf (AST.Variable rightName))) generalized)
            (binder, body) <- case branches of
                [CaseBranch pattern [GuardedRhs [] reflBody] []] | Just named <- reflBinder pattern -> Right (named, reflBody)
                [single] -> Left (UnsupportedCaseBranch single)
                _ -> Left (UnsupportedReflBranches branches)
            loweredMotive <- typeTerm context locals motiveExpression
            let reflexivity = AST.Application Explicit (AST.Application Explicit AST.Reflexivity typeA) left
                -- The branch binder shadows an outer name of the same spelling, so
                -- it is replaced first and its spelling is left out of the outer
                -- refinements.
                named = maybe body (\name -> substitute name reflexivity body) binder
                afterProof = if binder == Just targetName then named else substitute targetName reflexivity named
                refined = case rightSource of
                    Just name | binder /= Just name -> substitute name left afterProof
                    _ -> afterProof
            loweredBody <- go context locals refined
            loweredProof <- go context locals target
            pure (Core.Case loweredProof loweredMotive [Core.ReflAlt loweredBody])
        -- The name an irrefutable or reflexivity pattern binds, if it is accepted.
        reflBinder pattern = case pattern of
            PatCon constructor [] | constructor == AST.Identifier "Refl" -> Just Nothing
            PatWild -> Just Nothing
            PatVar name -> Just (Just name)
            PatAs name (PatCon constructor []) | constructor == AST.Identifier "Refl" -> Just (Just name)
            PatAs name PatWild -> Just (Just name)
            _ -> Nothing
        literalType headType typeArguments = case (headType, map stripLocations typeArguments) of
            (AST.PrimType primitive, []) -> primitive `elem` [PTInt, PTFloat, PTChar]
            (AST.Variable list, [AST.PrimType PTChar]) -> list == AST.Identifier "List"
            _ -> False
        constructorAlternative context locals dataName info parameterArguments indexSources branch = case branch of
            CaseBranch (PatCon constructor patterns) [GuardedRhs [] body] []
                | Just variables <- mapM patternVariable patterns -> do
                    unless (constructor `elem` map fst (dataConstructors info) && [dataName] == owners constructor) (Left (CaseConstructorMismatch dataName constructor))
                    case [source | source <- indexSources, source `elem` variables] of
                        source : _ -> Left (ShadowedCaseIndex source)
                        [] -> Right ()
                    constructorType <- maybe (Left (CaseConstructorMismatch dataName constructor)) Right (Map.lookup constructor (contextTypes context))
                    remaining <- maybe (Left (UnsupportedConstructorBinders constructor)) Right (instantiateLeadingParameters parameterArguments constructorType)
                    let localType = maybe (AST.Variable dataName) id (lookup constructor (dataConstructors info))
                        usedParameters = snd (foldr (\parameter@(_, name, domain) (needed, found) -> if Set.member name needed then (Set.union needed (freeVariables domain), parameter : found) else (needed, found)) (freeVariables localType, []) (dataParams info))
                        reserved = foldl (\taken (_, name, _) -> Set.insert (freshIdentifier name taken) taken) (Set.fromList (contextLocals context ++ variables)) usedParameters
                    (binders, result) <- replayBinders context constructor reserved variables remaining
                    let (_, resultArguments) = applicationSpine result
                        refinements = zip indexSources (drop (length (dataParams info)) resultArguments)
                        refinedBody = foldl (\acc (source, refinement) -> substitute source refinement acc) body refinements
                        bodyContext = foldl (\current (_, name, domain) -> extendContextType name domain current) context binders
                        names = [name | (_, name, _) <- binders]
                    Core.ConstructorAlt (Core.ConstructorRef dataName constructor) (length binders) <$> go bodyContext (reverse names ++ locals) refinedBody
            _ -> Left (UnsupportedCaseBranch branch)
        replayBinders context constructor taken variables expression = case (weakHeadNormalType context expression, variables) of
            (AST.Pi visibility binder domain codomain, _)
                | visibility /= Explicit ->
                    let name = freshIdentifier binder taken
                     in prepend (visibility, name, domain) <$> replayBinders context constructor (Set.insert name taken) variables (substitute binder (AST.Variable name) codomain)
            (AST.Pi _ binder domain codomain, name : rest) ->
                prepend (Explicit, name, domain) <$> replayBinders context constructor taken rest (substitute binder (AST.Variable name) codomain)
            (AST.Pi {}, []) -> Left (UnsupportedConstructorBinders constructor)
            (_, _ : _) -> Left (UnsupportedConstructorBinders constructor)
            (result, []) -> Right ([], result)
        prepend binder (binders, result) = (binder : binders, result)
        indexVariables bound = go' Set.empty
          where
            go' _ [] = Right []
            go' seen (argument : rest) = case stripLocations argument of
                AST.Variable name
                    | Set.member name bound && Set.notMember name seen -> (name :) <$> go' (Set.insert name seen) rest
                _ -> Left (UnsupportedCaseIndex argument)
        indexDomains info parameterArguments indexNames =
            let parameterNames = [name | (_, name, _) <- dataParams info]
                instantiate domain = foldl (\acc (name, argument) -> substitute name argument acc) domain (zip parameterNames parameterArguments)
                rename earlier domain = foldl (\acc (binder, fresh) -> if binder == AST.Identifier "_" then acc else substitute binder (AST.Variable fresh) acc) domain earlier
             in [rename (zip [binder | (_, binder, _) <- take position (dataIndices info)] (take position indexNames)) (instantiate domain) | (position, (_, _, domain)) <- zip [0 ..] (dataIndices info)]
        -- Core alternatives bind nothing, so an irrefutable name is replaced by
        -- the matched value.
        literalAlternative context locals target branch = case branch of
            CaseBranch (PatLit literal) [GuardedRhs [] body] [] -> Core.LiteralAlt literal <$> go context locals body
            CaseBranch PatWild [GuardedRhs [] body] [] -> Core.DefaultAlt <$> go context locals body
            CaseBranch (PatVar name) [GuardedRhs [] body] [] -> Core.DefaultAlt <$> go context locals (substitute name target body)
            CaseBranch (PatAs name PatWild) [GuardedRhs [] body] [] -> Core.DefaultAlt <$> go context locals (substitute name target body)
            CaseBranch (PatAs name (PatLit literal)) [GuardedRhs [] body] [] -> Core.LiteralAlt literal <$> go context locals (substitute name (AST.Literal literal) body)
            _ -> Left (UnsupportedCaseBranch branch)
        owners constructor = [owner | (owner, info) <- Map.toList declared, constructor `elem` map fst (dataConstructors info)]
    go context0 locals0 expression0

stripLocations :: Expression -> Expression
stripLocations expression = case expression of
    AST.Located _ inner -> stripLocations inner
    _ -> expression

-- | Like 'applicationSpine', keeping each application's visibility.
visibleSpine :: Expression -> (Expression, [(Visibility, Expression)])
visibleSpine expression = case stripLocations expression of
    AST.Application visibility function argument -> let (headTerm, arguments) = visibleSpine function in (headTerm, arguments ++ [(visibility, argument)])
    other -> (other, [])

-- | A head and its arguments, with locations stripped from the spine.
applicationSpine :: Expression -> (Expression, [Expression])
applicationSpine expression = case stripLocations expression of
    AST.Application _ function argument -> let (headTerm, arguments) = applicationSpine function in (headTerm, arguments ++ [argument])
    other -> (other, [])

patternVariable :: Pattern -> Maybe Identifier
patternVariable pattern = case pattern of
    PatVar name -> Just name
    _ -> Nothing

-- | Consumes the datatype's uniform parameter binders of a constructor type,
-- whatever their visibility, replacing each by the target's argument. What
-- remains starts with the constructor's fields.
instantiateLeadingParameters :: [Expression] -> Expression -> Maybe Expression
instantiateLeadingParameters [] expression = Just expression
instantiateLeadingParameters (argument : rest) expression = case stripLocations expression of
    AST.Pi _ binder _ codomain -> instantiateLeadingParameters rest (substitute binder argument codomain)
    _ -> Nothing
