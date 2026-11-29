module Generator (
    Seed (..),
    Generator,
    runGenerator,
    nextInt,
    chooseInt,
    elementOf,
    frequency,
    listOfLength,
    sized,
    resize,
    smaller
  ) where

import Data.Bits (shiftR, xor)
import Data.Word (Word64)

newtype Seed = Seed Word64
    deriving (Eq, Show)

newtype Generator a = Generator (Int -> Seed -> (a, Seed))

instance Functor Generator where
    fmap function (Generator run) = Generator $ \size seed ->
        let (result, nextSeed) = run size seed
         in (function result, nextSeed)

instance Applicative Generator where
    pure result = Generator (\_ seed -> (result, seed))
    Generator runFunction <*> Generator runArgument = Generator $ \size seed ->
        let (function, middleSeed) = runFunction size seed
            (argument, finalSeed) = runArgument size middleSeed
         in (function argument, finalSeed)

instance Monad Generator where
    Generator run >>= continuation = Generator $ \size seed ->
        let (result, nextSeed) = run size seed
            Generator runContinuation = continuation result
         in runContinuation size nextSeed

runGenerator :: Generator a -> Int -> Seed -> (a, Seed)
runGenerator (Generator run) = run

-- splitmix64: the state advances by a fixed odd constant and the output is a bijective mix of it.
nextInt :: Seed -> (Int, Seed)
nextInt (Seed state) = (fromIntegral (mixed `shiftR` 1), Seed advanced)
  where
    advanced = state + 0x9E3779B97F4A7C15
    firstMix = (advanced `xor` (advanced `shiftR` 30)) * 0xBF58476D1CE4E5B9
    secondMix = (firstMix `xor` (firstMix `shiftR` 27)) * 0x94D049BB133111EB
    mixed = secondMix `xor` (secondMix `shiftR` 31)

chooseInt :: Int -> Int -> Generator Int
chooseInt lowest highest
    | highest <= lowest = pure lowest
    | otherwise = Generator $ \_ seed ->
        let (raw, nextSeed) = nextInt seed
         in (lowest + raw `mod` (highest - lowest + 1), nextSeed)

elementOf :: [a] -> Generator a
elementOf [] = error "elementOf: empty list"
elementOf choices = (choices !!) <$> chooseInt 0 (length choices - 1)

frequency :: [(Int, Generator a)] -> Generator a
frequency weighted = case filter ((> 0) . fst) weighted of
    [] -> error "frequency: no alternative with a positive weight"
    alternatives -> chooseInt 1 (sum (map fst alternatives)) >>= pick alternatives
  where
    pick ((weight, generator) : remaining) ticket
        | ticket <= weight || null remaining = generator
        | otherwise = pick remaining (ticket - weight)
    pick [] _ = error "frequency: no alternative with a positive weight"

listOfLength :: Int -> Generator a -> Generator [a]
listOfLength count generator = sequenceA (replicate count generator)

sized :: (Int -> Generator a) -> Generator a
sized build = Generator (\size seed -> runGenerator (build size) size seed)

resize :: Int -> Generator a -> Generator a
resize size (Generator run) = Generator (\_ seed -> run (max 0 size) seed)

smaller :: Generator a -> Generator a
smaller generator = sized (\size -> resize (size `div` 2) generator)
