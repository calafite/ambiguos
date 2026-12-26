{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-23

-- | @deriving@ clauses, expanded into ordinary declarations.
--
-- Deriving is untrusted elaboration: for each class in the @deriving@ clause
-- of a data or record declaration it generates surface helper functions and
-- an @instance@ declaration, exactly as they could be written by hand. Those
-- are then checked like any other declaration (type checking, coverage,
-- termination), so a bug here can only produce a rejected program, never an
-- unsound one.
--
-- The expansion runs in the type checker, on the statement list, rather than
-- in the parser: the declaration keeps its @deriving@ clause (so formatting
-- reproduces it), and the generated declarations are placed after the whole
-- run of data declarations they belong to (so mutually recursive data types
-- are complete before any instance mentions them).
--
-- Generated names contain @#@, which no source program can write, so they
-- never clash with or capture user names.
module TypeChecker.Deriving
    ( expandDeriving
    , hasDerivingClause
    ) where

import AST
    ( CaseBranch (..)
    , Clause (..)
    , Expression (..)
    , GuardedRhs (..)
    , Identifier (..)
    , Literal (..)
    , Pattern (..)
    , PrimType (..)
    , RecordField (..)
    , Statement (..)
    , UniverseLevel (..)
    , Visibility (..)
    )
import Data.Char (isAlpha)
import Data.List (sortOn)
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Pretty (prettyExpression)
import Substitution (freeVariables)
import TypeChecker.Types (TypeDiagnostic, TypeError (..), plainDiagnostic)

-- | A data type (or record) reduced to what deriving needs: its name, its
-- parameters, and each constructor with the types of its fields.
data Target = Target
    { targetName :: !Identifier
    , targetParams :: ![(Identifier, Expression)]
    , targetConstructors :: ![(Identifier, [Expression])]
    , targetSiblings :: !(Set.Set Identifier)
    -- ^ The types of the same run of data declarations (the target among
    -- them) that derive the class at hand: a field of one of these types is
    -- compared by calling its helper directly, which keeps recursion
    -- structural and works before the instances exist.
    }

-- | What deriving one class for one type produces: helper definitions and
-- the instance that uses them.
data Derived = Derived
    { derivedRank :: !Int
    , derivedHelpers :: ![Statement]
    , derivedInstance :: !Statement
    }

-- | Whether a statement carries a non-empty @deriving@ clause.
hasDerivingClause :: Statement -> Bool
hasDerivingClause statement = case statement of
    DataDeclaration _ _ _ _ derived -> not (null derived)
    RecordDeclaration _ _ _ _ _ derived -> not (null derived)
    _ -> False

-- | Replace every @deriving@ clause by the declarations it stands for. The
-- declarations derived for a run of consecutive data declarations follow
-- the run; those of a record follow the record.
expandDeriving :: [Statement] -> Either TypeDiagnostic [Statement]
expandDeriving [] = Right []
expandDeriving statements@(DataDeclaration {} : _) = do
    let (run, rest) = dataRun Set.empty statements
        siblings className = Set.fromList [typeName | DataDeclaration typeName _ _ _ derived <- run, className `elem` derived]
    derived <- concat <$> traverse (deriveStatement siblings) run
    remaining <- expandDeriving rest
    pure (map withoutDeriving run ++ arrange derived ++ remaining)
expandDeriving (statement@(RecordDeclaration typeName _ _ _ _ _) : rest) = do
    derived <- deriveStatement (const (Set.singleton typeName)) statement
    remaining <- expandDeriving rest
    pure (withoutDeriving statement : arrange derived ++ remaining)
expandDeriving (statement : rest) = (statement :) <$> expandDeriving rest

-- | All helpers first (one run of definitions, so mutually recursive ones
-- are checked together), then the instances, superclasses first.
arrange :: [Derived] -> [Statement]
arrange derived = concatMap derivedHelpers derived ++ map derivedInstance (sortOn derivedRank derived)

-- | Consecutive data declarations, up to one redefining a name of the run
-- (the type checker groups them the same way).
dataRun :: Set.Set Identifier -> [Statement] -> ([Statement], [Statement])
dataRun seen (statement@(DataDeclaration name _ _ _ _) : rest)
    | Set.notMember name seen =
        let (run, remaining) = dataRun (Set.insert name seen) rest
         in (statement : run, remaining)
dataRun _ rest = ([], rest)

withoutDeriving :: Statement -> Statement
withoutDeriving statement = case statement of
    DataDeclaration name params universe constructors _ -> DataDeclaration name params universe constructors []
    RecordDeclaration name params universe fields constructor _ -> RecordDeclaration name params universe fields constructor []
    other -> other

deriveStatement :: (Identifier -> Set.Set Identifier) -> Statement -> Either TypeDiagnostic [Derived]
deriveStatement siblings statement = case statement of
    DataDeclaration name params universe constructors derived ->
        deriveAll siblings name derived (dataTarget name params universe constructors)
    RecordDeclaration name params universe fields constructor derived ->
        deriveAll siblings name derived (recordTarget name params universe fields (fromMaybe (Identifier ("mk" <> unIdentifier name)) constructor))
    _ -> Right []

-- | The classes in a fixed order (a superclass before its subclasses), each
-- derived once.
deriveAll :: (Identifier -> Set.Set Identifier) -> Identifier -> [Identifier] -> Either Text Target -> Either TypeDiagnostic [Derived]
deriveAll siblings name classes target = traverse deriveOne (sortOn classRank (Set.toList (Set.fromList classes)))
  where
    deriveOne className = case (lookup className derivers, target) of
        (Nothing, _) ->
            cannot className ("only Eq, Ord, Show and DecEq can be derived")
        (Just _, Left reason) -> cannot className reason
        (Just derive, Right t) ->
            let derivableTarget = t{targetSiblings = siblings className}
             in case functionField derivableTarget of
                    Just (constructor, fieldType) ->
                        cannot
                            className
                            ( "constructor "
                                <> unIdentifier constructor
                                <> " has a function-typed field ("
                                <> prettyExpression fieldType
                                <> "), and functions have no "
                                <> unIdentifier className
                                <> " instance"
                            )
                    Nothing -> case nestedRecursiveField derivableTarget of
                        Just (constructor, fieldType, recursiveType) ->
                            cannot
                                className
                                ( "constructor "
                                    <> unIdentifier constructor
                                    <> " has a nested recursive occurrence of "
                                    <> unIdentifier recursiveType
                                    <> " in field "
                                    <> prettyExpression fieldType
                                    <> "; termination of the generated helper cannot be proved"
                                )
                        Nothing ->
                            let (helpers, instanceDeclaration) = derive className derivableTarget
                             in Right (Derived (classRank className) helpers instanceDeclaration)
    cannot className reason = Left (plainDiagnostic (CannotDerive className name reason))
    classRank className = fromMaybe (length derivers) (lookup className (zip (map fst derivers) [0 :: Int ..]))

derivers :: [(Identifier, Identifier -> Target -> ([Statement], Statement))]
derivers =
    [ (Identifier "Eq", deriveEq)
    , (Identifier "Ord", deriveOrd)
    , (Identifier "Show", deriveShow)
    , (Identifier "DecEq", deriveDecEq)
    ]

functionField :: Target -> Maybe (Identifier, Expression)
functionField target =
    case [(constructor, field) | (constructor, fields) <- targetConstructors target, field <- fields, isFunctionType field] of
        found : _ -> Just found
        [] -> Nothing
  where
    isFunctionType field = case stripLocated field of
        Pi {} -> True
        _ -> False

-- | A recursive sibling below another type constructor, such as
-- @List (Rose a)@, cannot call a generated helper directly. Going through the
-- outer type's class instance would hide the recursive call from termination
-- checking, so reject it until deriving can produce an explicit traversal.
nestedRecursiveField :: Target -> Maybe (Identifier, Expression, Identifier)
nestedRecursiveField target =
    case
        [ (constructor, field, recursiveType)
        | (constructor, fields) <- targetConstructors target
        , field <- fields
        , siblingField target field == Nothing
        , recursiveType <- Set.toList (Set.intersection (targetSiblings target) (freeVariables field))
        ] of
        found : _ -> Just found
        [] -> Nothing

dataTarget :: Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> [(Identifier, Expression)] -> Either Text Target
dataTarget name params universe constructors = do
    plainParams <- explicitParameters params
    checkUnindexed universe
    if null constructors
        then Left "it has no constructors"
        else Right ()
    fields <- traverse (constructorFields (map fst plainParams)) constructors
    pure (Target name plainParams (zip (map fst constructors) fields) Set.empty)
  where
    constructorFields paramNames (constructor, constructorType) = peel constructorType
      where
        peel ty = case stripLocated ty of
            Pi Explicit binder domain codomain
                | Set.member binder (freeVariables codomain) ->
                    Left ("constructor " <> unIdentifier constructor <> " has a field that later types depend on")
                | otherwise -> (domain :) <$> peel codomain
            Pi _ _ _ _ -> Left ("constructor " <> unIdentifier constructor <> " has an implicit argument")
            result
                | returnsTarget paramNames result -> Right []
                | otherwise ->
                    Left
                        ( "it is an indexed family: constructor "
                            <> unIdentifier constructor
                            <> " returns "
                            <> prettyExpression result
                            <> " rather than the type applied to its parameters"
                        )
    returnsTarget paramNames result = isApplicationOf name paramNames result

recordTarget :: Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> [RecordField] -> Identifier -> Either Text Target
recordTarget name params universe fields constructor = do
    plainParams <- explicitParameters params
    checkUnindexed universe
    case [field | (index, field) <- zip [1 :: Int ..] fields, any (Set.member (recordFieldName field) . freeVariables . recordFieldType) (drop index fields)] of
        field : _ -> Left ("the type of a later field depends on field " <> unIdentifier (recordFieldName field))
        [] -> Right ()
    pure (Target name plainParams [(constructor, map recordFieldType fields)] Set.empty)

explicitParameters :: [(Visibility, Identifier, Expression)] -> Either Text [(Identifier, Expression)]
explicitParameters params
    | all (\(visibility, _, _) -> visibility == Explicit) params = Right [(param, kind) | (_, param, kind) <- params]
    | otherwise = Left "it has implicit parameters"

checkUnindexed :: Expression -> Either Text ()
checkUnindexed universe = case stripLocated universe of
    Pi {} -> Left "it is an indexed family (its type takes indices)"
    _ -> Right ()

-- | Whether an expression is @name p1 ... pn@ for exactly these parameters.
isApplicationOf :: Identifier -> [Identifier] -> Expression -> Bool
isApplicationOf name params expression = go (reverse params) (stripLocated expression)
  where
    go [] (Variable headName) = headName == name
    go (param : rest) (Application Explicit function argument) =
        stripLocated argument == Variable param && go rest (stripLocated function)
    go _ _ = False

stripLocated :: Expression -> Expression
stripLocated (Located _ inner) = stripLocated inner
stripLocated expression = expression

-- * Building blocks

ident :: Text -> Identifier
ident = Identifier

var :: Text -> Expression
var = Variable . Identifier

apps :: Expression -> [Expression] -> Expression
apps = foldl (Application Explicit)

arrow :: Expression -> Expression -> Expression
arrow = Pi Explicit (Identifier "_")

lambda :: Identifier -> Expression -> Expression
lambda binder = Lambda Explicit binder Nothing

caseOf :: Expression -> [(Pattern, Expression)] -> Expression
caseOf scrutinee branches =
    Case scrutinee Nothing [CaseBranch pattern [GuardedRhs [] body] [] | (pattern, body) <- branches]

nullary :: Text -> Pattern
nullary constructor = PatCon (Identifier constructor) []

clause :: Identifier -> [Pattern] -> Expression -> Clause
clause function patterns body = Clause function patterns [GuardedRhs [] body] []

definition :: Identifier -> Expression -> [Clause] -> Statement
definition function signature = FunctionDefinition False function (Just signature)

-- | A generated internal name: @derive#eq#T@, @derive#field#T#C#0@.
helperName :: [Text] -> Identifier
helperName parts = Identifier (Text.intercalate "#" ("derive" : parts))

-- | Pattern and term variables of the generated clauses.
indexed :: Text -> Int -> Identifier
indexed prefix index = Identifier (prefix <> "#" <> Text.pack (show index))

-- | The target type applied to its parameters.
targetType :: Target -> Expression
targetType target = apps (Variable (targetName target)) [Variable param | (param, _) <- targetParams target]

-- | The parameters a class constraint applies to: those whose kind is a
-- universe (a parameter of kind @Type -> Type@ cannot have an @Eq@ instance).
constrainedParams :: Target -> [Identifier]
constrainedParams target = [param | (param, kind) <- targetParams target, isUniverse (stripLocated kind)]
  where
    isUniverse (Universe _) = True
    isUniverse _ = False

-- | @{p1 :: k1} -> ... -> C p1 => ... -> body@, with constraints for the
-- given class (or none).
generalized :: Target -> Maybe Identifier -> Expression -> Expression
generalized target constraintClass body =
    foldr (\(param, kind) rest -> Pi Implicit param kind rest) constrained (targetParams target)
  where
    constrained = case constraintClass of
        Nothing -> body
        Just className ->
            foldr
                (\(index, param) rest -> Pi Instance (indexed "inst" index) (Application Explicit (Variable className) (Variable param)) rest)
                body
                (zip [0 ..] (constrainedParams target))

-- | @instance (C p1, ...) => C (T p1 ...) where methods@, as the parser
-- would produce it.
instanceFor :: Identifier -> Target -> [(Text, Expression)] -> Statement
instanceFor className target methods =
    InstanceDeclaration
        className
        [(Implicit, param, kind) | (param, kind) <- targetParams target]
        headType
        [(Identifier method, [clause (Identifier method) [] body]) | (method, body) <- methods]
  where
    classApplied = Application Explicit (Variable className) (targetType target)
    constraints = constrainedParams target
    headType
        | null constraints = targetType target
        | otherwise =
            foldr
                (\(index, param) rest -> Pi Instance (indexed "inst" index) (Application Explicit (Variable className) (Variable param)) rest)
                classApplied
                (zip [0 ..] constraints)

-- | The sibling type a field has (the target itself, or another type of
-- its run deriving the same class), whose helper is then called directly:
-- recursion stays structural for the termination checker, and needs no
-- instance that is still being defined.
siblingField :: Target -> Expression -> Maybe Identifier
siblingField target fieldType = case unfoldHead (stripLocated fieldType) of
    Variable typeName | Set.member typeName (targetSiblings target) -> Just typeName
    _ -> Nothing
  where
    unfoldHead (Application _ function _) = unfoldHead (stripLocated function)
    unfoldHead other = other

constructorPattern :: Text -> (Identifier, [Expression]) -> Pattern
constructorPattern prefix (constructor, fields) =
    PatCon constructor [PatVar (indexed prefix index) | index <- [0 .. length fields - 1]]

wildcardPattern :: (Identifier, [Expression]) -> Pattern
wildcardPattern (constructor, fields) = PatCon constructor (map (const PatWild) fields)

constructorTerm :: Identifier -> [Identifier] -> Expression
constructorTerm constructor arguments = apps (Variable constructor) (map Variable arguments)

fieldVariables :: Text -> [Expression] -> [Identifier]
fieldVariables prefix fields = [indexed prefix index | index <- [0 .. length fields - 1]]

-- | A method applied to two fields: the helper of a sibling type (named by
-- the helper prefix) or else the class method.
fieldCall :: Target -> Text -> Text -> Expression -> Identifier -> Identifier -> Expression
fieldCall target prefix method fieldType left right = case siblingField target fieldType of
    Just typeName -> apps (Variable (helperName [prefix, unIdentifier typeName])) [Variable left, Variable right]
    Nothing -> apps (var method) [Variable left, Variable right]

-- * Eq

deriveEq :: Identifier -> Target -> ([Statement], Statement)
deriveEq className target =
    ( [definition helper signature (map sameConstructor constructors ++ fallback)]
    , instanceFor className target
        [ ("==", Variable helper)
        , ("/=", lambda left (lambda right (caseOf (apps (Variable helper) [Variable left, Variable right]) [(nullary "True", var "False"), (nullary "False", var "True")])))
        ]
    )
  where
    helper = helperName ["eq", unIdentifier (targetName target)]
    constructors = targetConstructors target
    self = targetType target
    signature = generalized target (Just className) (arrow self (arrow self (var "Bool")))
    left = ident "x#"
    right = ident "y#"
    sameConstructor constructor@(_, fields) =
        clause helper [constructorPattern "x" constructor, constructorPattern "y" constructor] $
            foldr
                (\(fieldType, x, y) rest -> caseOf (fieldCall target "eq" "==" fieldType x y) [(nullary "True", rest), (nullary "False", var "False")])
                (var "True")
                (zip3 fields (fieldVariables "x" fields) (fieldVariables "y" fields))
    fallback
        | length constructors > 1 = [clause helper [PatWild, PatWild] (var "False")]
        | otherwise = []

-- * Ord

-- | Constructors compare in declaration order, fields lexicographically.
-- For constructor @Ci@ the clauses are @Ci xs, Ci ys@ (compare fields), then
-- @Ci _, _@ (= LT) and @_, Ci _@ (= GT): every pair of different
-- constructors reaches the clauses of the earlier one first.
deriveOrd :: Identifier -> Target -> ([Statement], Statement)
deriveOrd className target =
    ( [definition helper signature (concat (zipWith clausesFor [1 ..] constructors))]
    , instanceFor className target
        [ ("compare", Variable helper)
        , ("<", comparing True False False)
        , ("<=", comparing True True False)
        , (">", comparing False False True)
        , (">=", comparing False True True)
        ]
    )
  where
    helper = helperName ["compare", unIdentifier (targetName target)]
    constructors = targetConstructors target
    self = targetType target
    signature = generalized target (Just className) (arrow self (arrow self (var "Ordering")))
    left = ident "x#"
    right = ident "y#"
    bool flag = var (if flag then "True" else "False")
    comparing lt eq gt =
        lambda left . lambda right $
            caseOf (apps (Variable helper) [Variable left, Variable right])
                [(nullary "LT", bool lt), (nullary "EQ", bool eq), (nullary "GT", bool gt)]
    clausesFor :: Int -> (Identifier, [Expression]) -> [Clause]
    clausesFor position constructor@(_, fields) =
        clause helper [constructorPattern "x" constructor, constructorPattern "y" constructor]
            ( foldr
                (\(fieldType, x, y) rest -> caseOf (fieldCall target "compare" "compare" fieldType x y) [(nullary "LT", var "LT"), (nullary "EQ", rest), (nullary "GT", var "GT")])
                (var "EQ")
                (zip3 fields (fieldVariables "x" fields) (fieldVariables "y" fields))
            )
            : if position < length constructors
                then
                    [ clause helper [wildcardPattern constructor, PatWild] (var "LT")
                    , clause helper [PatWild, wildcardPattern constructor] (var "GT")
                    ]
                else []

-- * Show

-- | Haskell-style output: @C a b@, with nested arguments parenthesised by
-- the prelude's @showArgument@ when they contain spaces (@Just (Just 1)@);
-- a binary constructor operator is shown infix (@1 :> 2@).
deriveShow :: Identifier -> Target -> ([Statement], Statement)
deriveShow className target =
    ( [definition helper signature (map showConstructor (targetConstructors target))]
    , instanceFor className target [("show", Variable helper)]
    )
  where
    helper = helperName ["show", unIdentifier (targetName target)]
    stringType = Application Explicit (var "List") (PrimType PTChar)
    signature = generalized target (Just className) (arrow (targetType target) stringType)
    string = Literal . LitString
    append a b = apps (var "append") [a, b]
    showField fieldType x = case siblingField target fieldType of
        Just typeName -> Application Explicit (Variable (helperName ["show", unIdentifier typeName])) (Variable x)
        Nothing -> Application Explicit (var "show") (Variable x)
    argument fieldType x = Application Explicit (var "showArgument") (showField fieldType x)
    showConstructor constructor@(constructorName, fields) =
        clause helper [constructorPattern "x" constructor] $
            case zip fields (fieldVariables "x" fields) of
                [(leftType, x), (rightType, y)]
                    | symbolic constructorName ->
                        append (argument leftType x) (append (string (" " <> unIdentifier constructorName <> " ")) (argument rightType y))
                [] -> string (prefixName constructorName)
                arguments -> append (string (prefixName constructorName)) (spaced arguments)
    spaced arguments = case arguments of
        [] -> string ""
        [(fieldType, x)] -> append (string " ") (argument fieldType x)
        (fieldType, x) : rest -> append (string " ") (append (argument fieldType x) (spaced rest))
    prefixName constructorName
        | symbolic constructorName = "(" <> unIdentifier constructorName <> ")"
        | otherwise = unIdentifier constructorName
    symbolic (Identifier text) = case Text.uncons text of
        Just (c, _) -> not (isAlpha c || c == '_' || c == '[')
        Nothing -> False

-- * DecEq

-- | Decidable equality, with the proofs spelled out in terms of @J@:
--
-- * different constructors @Ci@, @Cj@: transporting along the equation
--   with the discriminator @is#Ci@ (@Void -> Void@ at @Ci@, @Void@
--   elsewhere) turns the identity on @Void@ into @Void@;
-- * the same constructor: decide the fields left to right; a @No@ for field
--   @k@ is lifted through injectivity (@J@ with the projection of field @k@,
--   which takes a default for the other constructors), and when every field
--   is @Yes@ the equations are combined by one @J@ per field.
deriveDecEq :: Identifier -> Target -> ([Statement], Statement)
deriveDecEq className target =
    ( discriminators ++ projections ++ [definition helper signature [decide i j | i <- constructors, j <- constructors]]
    , instanceFor className target [("decEq", Variable helper)]
    )
  where
    typeText = unIdentifier (targetName target)
    helper = helperName ["decEq", typeText]
    constructors = targetConstructors target
    self = targetType target
    several = length constructors > 1
    signature =
        generalized target (Just className) $
            Pi Explicit (ident "x#") self $
                Pi Explicit (ident "y#") self $
                    Application Explicit (var "Dec") (identity self (var "x#") (var "y#"))
    identity ty a b = apps Identity [ty, a, b]
    refl ty a = apps Reflexivity [ty, a]
    jRule ty from family base to proof = apps J [ty, from, family, base, to, proof]
    motive body = lambda (ident "z#") (lambda (ident "_") body)
    voidToVoid = arrow VoidType VoidType

    discriminatorName (constructor, _) = helperName ["is", typeText, unIdentifier constructor]
    discriminators
        | several =
            [ definition
                (discriminatorName constructor)
                (generalized target Nothing (arrow self (Universe TypeLevel)))
                [ clause (discriminatorName constructor) [wildcardPattern constructor] voidToVoid
                , clause (discriminatorName constructor) [PatWild] VoidType
                ]
            | constructor <- constructors
            ]
        | otherwise = []

    projectionName (constructor, _) index = helperName ["field", typeText, unIdentifier constructor, Text.pack (show index)]
    projections =
        [ definition
            projection
            (generalized target Nothing (arrow fieldType (arrow self fieldType)))
            ( clause projection [PatWild, PatCon constructorName [if k == index then PatVar (ident "w#") else PatWild | k <- [0 .. length fields - 1]]] (var "w#")
                : [clause projection [PatVar (ident "d#"), PatWild] (var "d#") | several]
            )
        | constructor@(constructorName, fields) <- constructors
        , (index, fieldType) <- zip [0 :: Int ..] fields
        , let projection = projectionName constructor index
        ]

    decide constructor@(constructorName, fields) other@(otherName, otherFields)
        | constructorName /= otherName =
            clause helper [constructorPattern "x" constructor, constructorPattern "y" other] $
                Application Explicit (var "No") $
                    lambda (ident "q#") $
                        jRule self
                            (constructorTerm constructorName xs)
                            (motive (Application Explicit (Variable (discriminatorName constructor)) (var "z#")))
                            (lambda (ident "v#") (var "v#"))
                            (constructorTerm otherName (fieldVariables "y" otherFields))
                            (var "q#")
        | otherwise =
            clause helper [constructorPattern "x" constructor, constructorPattern "y" constructor] $
                foldr decideField (Application Explicit (var "Yes") (equalityProof 0)) (zip [0 ..] fields)
      where
        xs = fieldVariables "x" fields
        ys = fieldVariables "y" fields
        whole = constructorTerm constructorName xs
        decideField (index, fieldType) rest =
            caseOf (fieldCall target "decEq" "decEq" fieldType (xs !! index) (ys !! index))
                [ (PatCon (ident "Yes") [PatVar (indexed "p" index)], rest)
                , (PatCon (ident "No") [PatVar (indexed "c" index)], refuted index fieldType)
                ]
        -- No (\q -> c_k (J T (C xs) (\z _ -> Id t_k x_k (field_k x_k z)) (Refl t_k x_k) (C ys) q))
        refuted index fieldType =
            Application Explicit (var "No") $
                lambda (ident "q#") $
                    Application Explicit (Variable (indexed "c" index)) $
                        jRule self
                            whole
                            (motive (identity fieldType (Variable (xs !! index)) (apps (Variable (projectionName constructor index)) [Variable (xs !! index), var "z#"])))
                            (refl fieldType (Variable (xs !! index)))
                            (constructorTerm constructorName ys)
                            (var "q#")
        -- A proof of Id T (C xs) (C x_0 .. x_{k-1} y_k .. y_n), from the
        -- equations p_k ..: one J per field, rewriting x_k to y_k.
        equalityProof index
            | index >= length fields = refl self whole
            | otherwise =
                jRule (fields !! index)
                    (Variable (xs !! index))
                    (motive (identity self whole (constructorTerm constructorName (take index xs ++ [ident "z#"] ++ drop (index + 1) ys))))
                    (equalityProof (index + 1))
                    (Variable (ys !! index))
                    (Variable (indexed "p" index))
