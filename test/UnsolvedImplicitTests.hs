{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module UnsolvedImplicitTests (testUnsolvedImplicit) where

import Data.Either (isLeft)
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseExpression)
import ProbeSupport (assertAccepted, assertRejected, checkText)
import Support (assert, orFail)
import TypeChecker (Context, renderTypeDiagnostic, synthesize)

{- | an implicit argument that nothing determines must be refused wherever the
elaborator would store it, because a stored placeholder stands for any term of
its type, a closed term of the empty type included.
-}
testUnsolvedImplicit :: Context -> IO ()
testUnsolvedImplicit preludeContext = do
    base <- checkText "unsolved implicit preamble" preludeContext preamble
    mapM_ (assertRejected base) refusedProbes
    mapM_ (assertAccepted base) acceptedProbes
    testExpressionProbes base

-- | declarations shared by the probes: arguments that no call site can determine.
preamble :: Text
preamble =
    Text.unlines
        [ "natHole :: {n :: Nat} -> Nat"
        , "natHole = Zero"
        , ""
        , "voidArg :: {v :: Void} -> Nat -> Void"
        , "voidArg = \\{v} -> \\n -> v"
        , ""
        , "class Loop a where"
        , "    lp :: a -> Void"
        , ""
        , "wrap :: {a :: Type} -> {d :: Loop a} -> a -> Void"
        , "wrap x = lp x"
        ]

-- | the name the diagnostic must use for the argument nothing determines.
voidMessage :: Text
voidMessage = "Cannot synthesize implicit argument 'v' of type:"

-- | the name the diagnostic must use for a natural number argument.
natMessage :: Text
natMessage = "Cannot synthesize implicit argument 'n' of type:"

-- | programs with an undetermined implicit argument in each place a declaration is stored.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("closed void by a function", "boom :: Void\nboom = voidArg Zero\n", voidMessage)
    , ("closed void by a class dictionary", "boom :: Void\nboom = wrap Zero\n", "Cannot synthesize implicit argument 'd' of type:")
    , ("closed void in a let", "boom :: Void\nboom = let x = voidArg Zero in x\n", voidMessage)
    , ("closed void in a where definition", "boom :: Void\nboom = go Zero\n  where\n    go :: Nat -> Void\n    go n = voidArg n\n", voidMessage)
    , ("closed void in a mutual group", "ev :: Nat -> Void\nev n = od n\n\nod :: Nat -> Void\nod n = voidArg n\n", voidMessage)
    , ("unused argument", "keep :: Nat -> Nat\nkeep x = const x natHole\n", natMessage)
    , ("unused argument under a lambda", "keep :: Nat -> Nat\nkeep = \\x -> const x natHole\n", natMessage)
    , ("case branch", "pick :: Nat -> Nat\npick n = case n of { Zero -> natHole; Succ k -> k }\n", natMessage)
    , ("partial definition", "partial loopy :: Nat -> Nat\nloopy n = Succ (const n natHole)\n", natMessage)
    , ("instance method", "class Sized a where\n    size :: a -> Nat\n\ninstance Sized Nat where\n    size n = const n natHole\n", natMessage)
    , ("constructor type", "data Wrapped :: Type where\n    MkWrapped :: Id Nat natHole Zero -> Wrapped\n", natMessage)
    , ("type alias", "Equation :: Prop\nEquation = Id Nat natHole Zero\n", natMessage)
    , ("record field", "record Cell :: Type where\n    fld :: Id Nat natHole Zero\n", natMessage)
    , ("proof term", "proof :: Id Nat natHole natHole\nproof = Refl Nat natHole\n", natMessage)
    , ("program entry", "main :: IO Unit\nmain = putStrLn (show natHole)\n", natMessage)
    ]

-- | programs that must keep checking: generalised definitions and arguments given in full.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("explicit argument", "given :: Nat\ngiven = natHole {Zero}\n")
    , ("inferred polymorphic constant", "emptyList = []\n")
    , ("inferred polymorphic function", "selfFn = \\x -> x\n")
    , ("argument fixed in a type", "fixed :: Id Nat (natHole {Zero}) (natHole {Zero})\nfixed = Refl Nat (natHole {Zero})\n")
    ]

-- | expressions entered in the repl or run on their own go through the same refusal.
testExpressionProbes :: Context -> IO ()
testExpressionProbes base = do
    refused <- orFail "unsolved implicit expression parse" (parseExpression "natHole")
    case synthesize base refused of
        Left diagnostic ->
            assert
                (natMessage `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                "an expression with an undetermined argument names it"
        Right _ -> assert False "an expression with an undetermined argument was accepted"
    given <- orFail "given implicit expression parse" (parseExpression "natHole {Zero}")
    assert (not (isLeft (synthesize base given))) "an expression with its argument given is accepted"
