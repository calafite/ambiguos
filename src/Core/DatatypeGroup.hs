-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-26

{- | what the members of a mutual group of datatypes must have in common.

a datatype and its partners are one inductive definition, so they have one recursor, whose members
live in one sort and share their parameters. a parameter is fixed when every field that holds a
member, directly or as the result of a function, repeats it at the same position.
the first parameter that is not fixed and all those after it are indices for the recursor. each
constructor then holds the index as a field, so its type must fit in the sort of the datatype, unless
that is the sort of propositions. this is the rule of the kernel of Lean, which asks the program to
write such a parameter as an index. here it may stay a parameter, since a constructor that repeats
it in its result matches at every argument. how many parameters are fixed is computed here, and
nothing is taken from the elaborator.
-}
module Core.DatatypeGroup (
    GroupFault (..),
    groupFaults,
    peelNormalized,
) where

import AST (Identifier, Visibility)
import Core.Check (convertible, inferSort, weakHeadNormalize)
import Core.Error (CoreError (..))
import Core.Level (levelAtMostChecked, levelIsZero)
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..))
import Core.Term (applicationSpine)
import qualified Data.Map.Strict as Map

-- | why some datatypes are not one inductive definition.
data GroupFault
    = -- | two members with different sorts, each with the sort it ends in.
      GroupSortsDiffer !Identifier !Term !Identifier !Term
    | -- | a member with a parameter that is not fixed, given by its position, whose type lives in a larger sort than the member.
      GroupIndexTooLarge !Identifier !Int !Term !Term
    deriving (Eq, Show)

-- | the kind of a member, read once: the types of its parameters, and the sort it ends in.
data Member = Member
    { memberName :: !Identifier
    , memberParameters :: ![Term]
    , memberSort :: !Term
    , memberConstructors :: ![Term]
    }

{- | normalize leading products without reducing under a binder. the returned
telescope is ordered from outermost to innermost, and evaluator errors pass
through unchanged.
-}
peelNormalized :: GlobalEnv -> Term -> Either CoreError ([(Visibility, Term)], Term)
peelNormalized env term = do
    normalized <- weakHeadNormalize env term
    case normalized of
        Pi visibility domain codomain -> do
            (rest, result) <- peelNormalized env codomain
            pure ((visibility, domain) : rest, result)
        _ -> Right ([], normalized)

{- | every fault of one group, given by the names of its members. a type that the core cannot finish
reading leaves the whole group undecided, and is returned with the datatype it belongs to.
-}
groupFaults :: GlobalEnv -> [Identifier] -> Either (Identifier, CoreError) [GroupFault]
groupFaults env names = do
    members <- sequence [readMember env name declaration | name <- names, Just declaration <- [Map.lookup name (globalDataDeclarations env)]]
    fixed <- fixedParameters env members
    indices <- traverse (largeIndices env fixed) members
    sorts <- sortFaults env members
    pure (sorts ++ concat indices)

-- | the members that live in another sort than the first one.
sortFaults :: GlobalEnv -> [Member] -> Either (Identifier, CoreError) [GroupFault]
sortFaults _ [] = Right []
sortFaults env (first : others) = concat <$> traverse compareMember others
  where
    -- | compare the result sorts without converting exhaustion into inequality.
    compareMember other = do
        same <- attributed (memberName other) (convertible env (memberSort first) (memberSort other))
        pure [GroupSortsDiffer (memberName first) (memberSort first) (memberName other) (memberSort other) | not same]

-- | read the kind of one member.
readMember :: GlobalEnv -> Identifier -> DataDecl -> Either (Identifier, CoreError) Member
readMember env name declaration = do
    (binders, sort) <- attributed name (peelNormalized env (coreDataType declaration))
    pure (Member name (take (coreDataParameterCount declaration) (map snd binders)) sort (Map.elems (coreDataConstructors declaration)))

{- | how many leading parameters every field of every constructor of the group repeats.
the types of these parameters agree in all members without a comparison: a field that repeats them in
another member is well typed only when they do, and such fields connect all the members.
-}
fixedParameters :: GlobalEnv -> [Member] -> Either (Identifier, CoreError) Int
fixedParameters env members = foldl min largest . concat <$> traverse repeatedBy members
  where
    largest = maximum (0 : map (length . memberParameters) members)
    names = map memberName members
    repeatedBy owner = attributed (memberName owner) (concat <$> traverse (repeatedInFields env names (length (memberParameters owner))) (memberConstructors owner))

-- | how many leading types two telescopes have in common.
commonPrefix :: GlobalEnv -> [Term] -> [Term] -> Either CoreError Int
commonPrefix env left right = length . takeWhile id <$> sequence (zipWith (convertible env) left right)

{- | for every field of a constructor that holds a member of the group, how many leading parameters it
repeats. the parameters are the outermost binders of the constructor, so their numbers grow by one
below each binder.
-}
repeatedInFields :: GlobalEnv -> [Identifier] -> Int -> Term -> Either CoreError [Int]
repeatedInFields env names parameters constructorType = do
    (binders, _) <- peelNormalized env constructorType
    concat <$> sequence (drop parameters (zipWith fieldPrefix [0 ..] (map snd binders)))
  where
    fieldPrefix depth field = do
        normalized <- weakHeadNormalize env field
        case (normalized, applicationSpine normalized) of
            (Pi _ _ codomain, _) -> fieldPrefix (depth + 1) codomain
            (_, (Global (DataRef held), arguments)) | held `elem` names -> pure <$> commonPrefix env [Bound (depth - 1 - position) | position <- [0 .. parameters - 1]] (map snd arguments)
            _ -> pure []

-- | the parameters of a member after the fixed ones whose types do not fit in its sort. a proposition takes any.
largeIndices :: GlobalEnv -> Int -> Member -> Either (Identifier, CoreError) [GroupFault]
largeIndices env fixed owner = concat <$> traverse tooLarge (drop fixed (zip3 [0 ..] scopes parameters))
  where
    parameters = memberParameters owner
    scopes = scanl (flip (:)) [] parameters
    tooLarge (position, locals, domain) = do
        domainSort <- attributed (memberName owner) (inferSort env locals domain)
        fits <- attributed (memberName owner) (fitsIn domainSort (memberSort owner))
        pure [GroupIndexTooLarge (memberName owner) position domainSort (memberSort owner) | not fits]

-- | whether a constructor of a datatype in the second sort may hold a field whose type lives in the first one.
fitsIn :: Term -> Term -> Either CoreError Bool
fitsIn fieldSort dataSort = case (fieldSort, dataSort) of
    (Sort fieldLevel, Sort dataLevel)
        | levelIsZero dataLevel -> Right True
        | otherwise -> either (const (Left LevelComparisonExhausted)) Right (levelAtMostChecked fieldLevel dataLevel)
    _ -> Right False

-- | name the datatype whose type the core could not finish reading.
attributed :: Identifier -> Either CoreError a -> Either (Identifier, CoreError) a
attributed name = either (Left . (,) name) Right
