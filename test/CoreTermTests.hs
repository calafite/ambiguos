-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | putting a term for the variable of a binder, the operation under every reduction of the core.

the core does it in one walk. the definition from the literature is written out here in three (raise the
replacement, replace, lower the rest) and both have to give the same term for a spread of open terms.
-}
module CoreTermTests (testCoreTerms) where

import AST (Identifier (..), Visibility (..))
import Core.Syntax (CaseAlt (..), GlobalRef (..), Term (..), typeSort)
import Core.Term (shift, substituteTop)
import qualified Data.Text as Text
import Support (assert)

-- | some terms by hand, then a few thousand made from numbers.
testCoreTerms :: IO ()
testCoreTerms = do
    assert (substituteTop (Bound 4) (Bound 0) == Bound 4) "the variable of the binder is not replaced"
    assert (substituteTop (Bound 4) (Bound 3) == Bound 2) "a variable outside the binder keeps its number"
    assert (substituteTop (Bound 4) (Lambda Explicit typeSort (Bound 0)) == Lambda Explicit typeSort (Bound 0)) "a variable of an inner binder is replaced"
    assert (substituteTop (Bound 4) (Lambda Explicit typeSort (Bound 1)) == Lambda Explicit typeSort (Bound 5)) "the replacement is not raised under a binder"
    assert (substituteTop (Bound 4) (matchOf (Bound 2)) == matchOf (Bound 6)) "the replacement is not raised under the fields of a pattern"
    assert (shift 0 0 (matchOf (Bound 2)) == matchOf (Bound 2)) "raising by nothing changes a term"
    let different = [seed | seed <- [1 .. 4000], not (agreesOn seed)]
    assert (null different) ("the two definitions differ for the terms with the numbers " ++ show (take 5 different))
    assert (length [() | seed <- [1 .. 4000], countFree 0 (bodyOf seed) > 0] > 2000) "most of the terms do not mention the variable, so they test nothing"
  where
    matchOf body = Case typeSort typeSort [pairAlternative 2 body, DefaultAlt typeSort]
    agreesOn seed = substituteTop (replacementOf seed) (bodyOf seed) == inThreeWalks (replacementOf seed) (bodyOf seed)
    bodyOf seed = fst (makeTerm (6 :: Int) (seed * 7919))
    replacementOf seed = fst (makeTerm (3 :: Int) (seed * 104729 + 1))

-- | the textbook definition: raise the replacement above the binder, replace the variable, lower what is left.
inThreeWalks :: Term -> Term -> Term
inThreeWalks replacement body = shift (-1) 0 (replaceAt 0 (shift 1 0 replacement) body)

-- | replace one variable, and raise the replacement at every binder on the way.
replaceAt :: Int -> Term -> Term -> Term
replaceAt index replacement term = case term of
    Bound found -> if found == index then replacement else term
    Lambda visibility domain body -> Lambda visibility (same domain) (under 1 body)
    Pi visibility domain body -> Pi visibility (same domain) (under 1 body)
    Let annotation value body -> Let (same annotation) (same value) (under 1 body)
    Application visibility function argument -> Application visibility (same function) (same argument)
    ByRun statement -> ByRun (same statement)
    Case scrutinee motive alternatives -> Case (same scrutinee) (same motive) (map branch alternatives)
    _ -> term
  where
    same = replaceAt index replacement
    under count = replaceAt (index + count) (shift count 0 replacement)
    branch alternative = case alternative of
        ConstructorAlt constructor count body -> ConstructorAlt constructor count (under count body)
        LiteralAlt literal body -> LiteralAlt literal (same body)
        DefaultAlt body -> DefaultAlt (same body)
        ReflAlt body -> ReflAlt (same body)

-- | how often a term mentions one variable.
countFree :: Int -> Term -> Int
countFree index term = case term of
    Bound found -> if found == index then 1 else 0
    Lambda _ domain body -> countFree index domain + countFree (index + 1) body
    Pi _ domain body -> countFree index domain + countFree (index + 1) body
    Let annotation value body -> countFree index annotation + countFree index value + countFree (index + 1) body
    Application _ function argument -> countFree index function + countFree index argument
    ByRun statement -> countFree index statement
    Case scrutinee motive alternatives -> countFree index scrutinee + countFree index motive + sum (map branch alternatives)
    _ -> 0
  where
    branch alternative = case alternative of
        ConstructorAlt _ count body -> countFree (index + count) body
        LiteralAlt _ body -> countFree index body
        DefaultAlt body -> countFree index body
        ReflAlt body -> countFree index body

-- | an open term of a bounded depth made from a number, and the number for the next one.
makeTerm :: Int -> Int -> (Term, Int)
makeTerm depth seed
    | depth == 0 || choice < 3 = (Bound (next `mod` 6), step next)
    | choice == 3 = two (Lambda Explicit)
    | choice == 4 = two (Pi Implicit)
    | choice == 5 = three Let
    | choice < 9 = two (Application Explicit)
    | choice == 9 = let (statement, end) = smaller next in (ByRun statement, end)
    | otherwise = three (\scrutinee first second -> Case scrutinee typeSort [pairAlternative (next `mod` 4) first, DefaultAlt second, ReflAlt first])
  where
    next = step seed
    choice = (next `div` 64) `mod` 12
    smaller = makeTerm (depth - 1)
    two build =
        let (first, after) = smaller next
            (second, end) = smaller after
         in (build first second, end)
    three build =
        let (first, after) = smaller next
            (second, later) = smaller after
            (third, end) = smaller later
         in (build first second third, end)

-- | the branch of a constructor that binds the given number of fields.
pairAlternative :: Int -> Term -> CaseAlt
pairAlternative = ConstructorAlt (ConstructorRef pair pair)
  where
    pair = Identifier (Text.pack "Pair")

-- | the next number of a linear congruential generator, so the same terms are made on every machine.
step :: Int -> Int
step number = (number * 1103515245 + 12345) `mod` 2147483648
