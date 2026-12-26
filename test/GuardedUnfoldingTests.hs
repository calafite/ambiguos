{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module GuardedUnfoldingTests (testGuardedUnfolding) where

import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import Support (assert, orFail)
import System.Timeout (timeout)
import Control.Exception (evaluate)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)

-- | the recursive functions the probes build on: a function that is true on every number, a
-- parity function and the relation of equal parity.
preamble :: Text
preamble =
    Text.unlines
        [ "alwaysTrue :: Nat -> Bool"
        , "alwaysTrue Zero = True"
        , "alwaysTrue (Succ n) = alwaysTrue n"
        , ""
        , "parityOf :: Nat -> Bool"
        , "parityOf Zero = True"
        , "parityOf (Succ n) = not (parityOf n)"
        , ""
        , "SameParityOf :: Nat -> Nat -> Prop"
        , "SameParityOf a b = Id Bool (parityOf a) (parityOf b)"
        , ""
        , "ProofFamily :: Prop"
        , "ProofFamily = (a :: Nat) -> Id Bool True (alwaysTrue a)"
        , ""
        , "PickType :: Bool -> Type -> Type"
        , "PickType True t = t"
        , "PickType False t = Nat"
        , ""
        , "FamilyOfTypes :: Nat -> Type"
        , "FamilyOfTypes Zero = Nat"
        , "FamilyOfTypes (Succ n) = FamilyOfTypes n"
        , ""
        ]

-- | declarations whose field types apply a recursive function to a bound variable; every one
-- must check, and none may take longer than the time limit.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a field applies a recursive function to a bound variable", "data Holder = Holder ((a :: Nat) -> Id Bool True (alwaysTrue a))\n")
    , ("a field is a quotient by a recursive relation", "data QuotientHolder = QuotientHolder (Quot Nat SameParityOf)\n")
    , ("a field applies a recursive function to a parameter", "data ParameterHolder (n :: Nat) = ParameterHolder (Id Bool True (alwaysTrue n))\n")
    , ("a field is a definition that unfolds to such a family", "data DefinitionHolder = DefinitionHolder ProofFamily\n")
    , ("a field is a recursive family of types", "data FamilyHolder = FamilyHolder ((a :: Nat) -> FamilyOfTypes a)\n")
    , ("a constructor of an indexed family", "data Indexed :: Nat -> Type where\n    MkIndexed :: (a :: Nat) -> Id Bool True (alwaysTrue a) -> Indexed a\n")
    , ("a record field", "record RecordHolder :: Type where\n    constructor MkRecordHolder\n    proofOf :: (a :: Nat) -> Id Bool True (alwaysTrue a)\n")
    , ("a mutual group", "data First = MkFirst ((a :: Nat) -> Id Bool True (alwaysTrue a)) | FirstNext Second\n\ndata Second = MkSecond First\n")
    , ("a field below a function type", "data Nested = Nested (Nat -> (a :: Nat) -> Id Bool True (alwaysTrue a))\n")
    ]

-- | declarations that must stay refused, and the text the diagnostic must mention.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("a recursive occurrence in a negative position", "data Negative = Negative ((a :: Nat) -> (Negative -> Bool))\n", "positive")
    , ("a recursive occurrence under a recursive function", "data Under = Under ((a :: Nat) -> Id Bool True (alwaysTrue a) -> (Under -> Bool))\n", "positive")
    , ("a recursive occurrence in a type computed by a stuck case", "data Computed = Computed ((b :: Bool) -> PickType b Computed)\n", "positive")
    ]

-- | the seconds a probe may take; a looping check is cut off and reported as a failure.
timeLimitMicroseconds :: Int
timeLimitMicroseconds = 10 * 1000000

-- | run every probe against a context that already has the prelude.
testGuardedUnfolding :: Context -> IO ()
testGuardedUnfolding preludeContext = do
    base <- checkWithinLimit "unfolding preamble" preludeContext preamble
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) rejectedProbes

-- | check source text in a context, failing the suite on a diagnostic or on a check that does not finish.
checkWithinLimit :: String -> Context -> Text -> IO Context
checkWithinLimit label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    outcome <- timeout timeLimitMicroseconds (evaluate (checkStatements context statements))
    case outcome of
        Nothing -> assert False (label ++ ": the check did not finish within the time limit") >> pure context
        Just (Left diagnostic) -> assert False (label ++ ": " ++ show diagnostic) >> pure context
        Just (Right (updated, _, _)) -> pure updated

-- | assert that the checker accepts a declaration in time.
assertAccepted :: Context -> (String, Text) -> IO ()
assertAccepted base (label, source) = checkWithinLimit label base source >> pure ()

-- | assert that the checker refuses a declaration, in time, with the expected diagnostic text.
assertRejected :: Context -> (String, Text, Text) -> IO ()
assertRejected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    outcome <- timeout timeLimitMicroseconds (evaluate (checkStatements base statements))
    case outcome of
        Nothing -> assert False (label ++ ": the check did not finish within the time limit")
        Just (Left diagnostic) ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Just (Right _) -> assert False (label ++ ": the checker accepted the declaration")
