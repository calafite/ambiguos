{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | recursive local functions in the core, which reads them as definitions of their own.

the valid programs go through both checkers. the core alone has to refuse a local function that does not
end, one that does not have its declared type, and an equation between two functions that captured
different values, so these are put into a context behind the back of the elaborator.
-}
module CoreLocalRecursionTests (testCoreLocalRecursion) where

import AST (CaseBranch (..), Expression (..), Identifier (..), Statement (..), Visibility (..))
import Control.Monad (forM_)
import Core.Gate (verifyCoreContext)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context (..))

-- | programs that both checkers read, equations that the core must refuse by itself, and local functions changed by hand.
testCoreLocalRecursion :: Context -> IO ()
testCoreLocalRecursion preludeContext = do
    assertProbes preludeContext readPrograms []
    forM_ falseClaims $ \(label, source) -> do
        checked <- checkText label preludeContext source
        assert (verifyCoreContext checked == Right ()) (label ++ ": the core refuses the valid part: " ++ show (verifyCoreContext checked))
        refusedWith "mismatch" label checked{contextTypes = maybe id (Map.insert (Identifier "same")) (Map.lookup (Identifier "Claim") (contextValues checked)) (contextTypes checked)}
    walk <- checkText "the function to change" preludeContext "walk :: Nat -> Nat\nwalk n = go n\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = go k\n"
    assert (verifyCoreContext walk == Right ()) ("the function to change is refused: " ++ show (verifyCoreContext walk))
    let changed body = walk{contextValues = Map.adjust (withLocalBody body) (Identifier "walk") (contextValues walk)}
        call name argument = Application Explicit (Variable name) argument
    assert (contextValues (changed (\_ argument -> argument)) /= contextValues walk) "no local function was changed"
    assert (verifyCoreContext (changed (\_ argument -> argument)) == Right ()) "a function that returns its argument is refused"
    refusedWith "terminat" "a function that calls itself with its own argument" (changed call)
    refusedWith "terminat" "a function that calls itself with a larger argument" (changed (\name -> call name . call (Identifier "Succ")))
    refusedWith "mismatch" "a function with another result than it declares" (changed (\_ _ -> Variable (Identifier "True")))

-- | assert that the core alone refuses a context, with the given word in its message.
refusedWith :: String -> String -> Context -> IO ()
refusedWith word label context = case verifyCoreContext context of
    Left message -> assert (word `isInfixOf` show message) (label ++ ": another refusal: " ++ show message)
    Right () -> assert False (label ++ ": the core accepts it")

{- | gives the first local definition below the parameters of a function another body.
the new body is made from the name of the definition and the parameter that it gets.
-}
withLocalBody :: (Identifier -> Expression -> Expression) -> Expression -> Expression
withLocalBody body expression = case expression of
    Located range inner -> Located range (withLocalBody body inner)
    Lambda visibility name domain inner -> Lambda visibility name domain (withLocalBody body inner)
    Case target motive (branch@CaseBranch{branchWhere = Definition partial name annotation _ : others} : branches) ->
        Case target motive (branch{branchWhere = Definition partial name annotation (Lambda Explicit parameter (Just (Variable (Identifier "Nat"))) (body name (Variable parameter))) : others} : branches)
    _ -> expression
  where
    parameter = Identifier "argument"

-- | valid programs with a statement by computation, so a wrong reading of the local function is seen.
readPrograms :: [(String, Text)]
readPrograms =
    [ ("a captured value", waiting <> "same :: (n m :: Nat) -> Id Nat (f n (Succ m)) (f n m)\nsame n m = Refl Nat (f n m)\n")
    , ("two functions that call each other", "f :: Nat -> Nat -> Nat\nf n m = go m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = back k\n    back :: Nat -> Nat\n    back Zero = Succ n\n    back (Succ k) = go k\n\nsame :: (n m :: Nat) -> Id Nat (f n (Succ (Succ m))) (f n m)\nsame n m = Refl Nat (f n m)\n\nend :: (n :: Nat) -> Id Nat (f n (Succ Zero)) (Succ n)\nend n = Refl Nat (Succ n)\n")
    , ("a block inside a block", "f :: Nat -> Nat -> Nat\nf n m = outer m\n  where\n    outer :: Nat -> Nat\n    outer j = inner j\n      where\n        inner :: Nat -> Nat\n        inner Zero = n\n        inner (Succ k) = Succ (inner k)\n\nsum :: Id Nat (f (Succ Zero) (Succ Zero)) (Succ (Succ Zero))\nsum = Refl Nat (Succ (Succ Zero))\n")
    , ("another definition of the block", "f :: List Int -> Int -> Int\nf xs d = go xs\n  where\n    base :: Int\n    base = d + 1\n    go :: List Int -> Int\n    go [] = base\n    go (y : ys) = y + go ys\n\neight :: Id Int (f (1 : 2 : []) 4) 8\neight = Refl Int 8\n")
    , ("a definition that is written before the function it uses", "f :: Nat -> Nat\nf n = twice\n  where\n    twice :: Nat\n    twice = go (go n)\n    go :: Nat -> Nat\n    go Zero = Zero\n    go (Succ k) = go k\n\nzero :: Id Nat (f (Succ Zero)) Zero\nzero = Refl Nat Zero\n")
    , ("an integer that counts down", "f :: Int -> Int\nf n = go n 0\n  where\n    go :: Int -> Int -> Int\n    go k total = if k <= 0 then total else go (k - 1) (total + k)\n\nsix :: Id Int (f 3) 6\nsix = Refl Int 6\n")
    , ("a captured type", "turn :: {a :: Type} -> List a -> List a\nturn xs = go xs []\n  where\n    go :: List a -> List a -> List a\n    go [] done = done\n    go (y : ys) done = go ys (y : done)\n\nturned :: Id (List Int) (turn (1 : 2 : [])) (2 : 1 : [])\nturned = Refl (List Int) (2 : 1 : [])\n")
    , ("an indexed family", "data Vec (a :: Type) :: Nat -> Type where\n    VNil :: Vec a Zero\n    VCons :: {n :: Nat} -> a -> Vec a n -> Vec a (Succ n)\n\neach :: {a b :: Type} -> {n :: Nat} -> (a -> b) -> Vec a n -> Vec b n\neach g v = go v\n  where\n    go :: {m :: Nat} -> Vec a m -> Vec b m\n    go VNil = VNil\n    go (VCons x xs) = VCons (g x) (go xs)\n\none :: Id (Vec Bool (Succ Zero)) (each not (VCons True VNil)) (VCons False VNil)\none = Refl (Vec Bool (Succ Zero)) (VCons False VNil)\n")
    , ("a local function that calls the function around it", "f :: Nat -> Nat\nf Zero = Zero\nf (Succ n) = go n\n  where\n    go :: Nat -> Nat\n    go Zero = f n\n    go (Succ k) = go k\n\nzero :: Id Nat (f (Succ (Succ Zero))) Zero\nzero = Refl Nat Zero\n")
    , ("one block in two branches with different values", "data Three = One | Two | Many Nat\n\ntag :: Three -> Nat\ntag One = Zero\ntag Two = Succ Zero\ntag (Many n) = Succ (Succ n)\n\nf :: Three -> Nat -> Nat\nf x n = case x of\n    One -> Zero\n    other -> go n\n      where\n        go :: Nat -> Nat\n        go Zero = tag other\n        go (Succ k) = go k\n\ntwo :: Id Nat (f Two (Succ Zero)) (Succ Zero)\ntwo = Refl Nat (Succ Zero)\n\nmany :: (n m :: Nat) -> Id Nat (f (Many n) Zero) (Succ (Succ n))\nmany n m = Refl Nat (Succ (Succ n))\n")
    , ("two functions with local functions of one name", waiting <> "g :: Nat -> Nat\ng m = go m\n  where\n    go :: Nat -> Nat\n    go Zero = Succ Zero\n    go (Succ k) = go k\n\nthree :: Id Nat (addition (f (Succ Zero) (Succ Zero)) (g (Succ Zero))) (Succ (Succ Zero))\nthree = Refl Nat (Succ (Succ Zero))\n")
    , ("a local function without a type", "twice :: Nat -> Nat\ntwice n = go n\n  where\n    go Zero = Zero\n    go (Succ k) = Succ (Succ (go k))\n")
    , ("local functions without a type that call each other", "parity :: Nat -> Bool\nparity n = ev n\n  where\n    ev Zero = True\n    ev (Succ k) = od k\n    od Zero = False\n    od (Succ k) = ev k\n")
    , ("a partial function with a local function that ends", "partial f :: Int -> Int\nf n = f (go n)\n  where\n    go :: Int -> Int\n    go k = if k <= 0 then 0 else go (k - 1)\n")
    ]

-- | valid programs with a false statement beside the valid one, whose proof the core gets for the false one.
falseClaims :: [(String, Text)]
falseClaims =
    [ ("other captured values", waiting <> "same :: (m :: Nat) -> Id Nat (f Zero m) (f Zero m)\nsame m = Refl Nat (f Zero m)\n\nClaim :: Prop\nClaim = (m :: Nat) -> Id Nat (f Zero m) (f (Succ Zero) m)\n")
    , ("another result", waiting <> "same :: Id Nat (f Zero (Succ Zero)) Zero\nsame = Refl Nat Zero\n\nClaim :: Prop\nClaim = Id Nat (f Zero (Succ Zero)) (Succ Zero)\n")
    , ("swapped captured values", "f :: Nat -> Nat -> Nat -> Nat\nf n j m = go m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = back k\n    back :: Nat -> Nat\n    back Zero = j\n    back (Succ k) = go k\n\nsame :: (n j m :: Nat) -> Id Nat (f n j m) (f n j m)\nsame n j m = Refl Nat (f n j m)\n\nClaim :: Prop\nClaim = (n j m :: Nat) -> Id Nat (f n j m) (f j n m)\n")
    , ("one block in two branches", "f :: Bool -> Nat -> Nat\nf b n = case b of\n    other -> go n\n      where\n        go :: Nat -> Nat\n        go Zero = if other then Zero else Succ Zero\n        go (Succ k) = go k\n\nsame :: (n :: Nat) -> Id Nat (f True n) (f True n)\nsame n = Refl Nat (f True n)\n\nClaim :: Prop\nClaim = (n :: Nat) -> Id Nat (f True n) (f False n)\n")
    ]

-- | a function whose local function returns what it captured.
waiting :: Text
waiting = "f :: Nat -> Nat -> Nat\nf n m = go m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = go k\n\n"
