# Revision history for ambiguos

## [Unreleased]

Entries marked *(soundness)* close a way to prove `Void` or a false equation by
`Refl`, in the elaborator, the independent Core, or both.

### Breaking changes

Universes and propositions

- Sorts are numbered as in Lean: `Type 0` now means `Type`, and the universe that used to be `Type 0` is `Type 1`. Nothing warns when old text still checks.
- Universes are no longer cumulative. Write the universe a type lives in; `up :: Type 1; up = Nat` is refused.
- `Id` lives in `Prop`, so it cannot instantiate a `Type` parameter (`Maybe (Id Nat Zero Zero)` is refused). `Dec`, `IsYes` and `fromYes` take `p :: Prop`. Wrap an identity in a datatype to store it.
- A `Type` is not accepted where `Prop` is expected, nor the other way round, and an unapplied type family is not a type.

Datatypes

- A parameter that a constructor changes counts as an index, and so does every parameter after it. `data Vec (n :: Nat) (a :: Type) :: Type` no longer checks; write `data Vec (a :: Type) :: Nat -> Type`.
- Members of a mutual group must live in one sort, and a parameter that changes in a field, or that a partner lacks, counts as an index too.
- A datatype may not occur in the arguments of the type its own constructors return, such as `MkSelf :: ... -> Self (Self p)` *(soundness)*.
- `Bool`, `Nat`, `Maybe` and `List` must declare their constructors in the standard order, which the native runtime relies on.
- Literals and primitive operations have their types only over the standard datatypes, and the constructor names `[]` and `:` are reserved for the standard list *(soundness)*.

Matching and equality

- A match refines a variable from an equation between types only when the two sides are definitionally equal. Type formers are neither injective nor disjoint, so `Id Type (I a) (I b)` no longer gives `a = b`, and a clash between two types no longer proves a match impossible *(soundness)*.
- A name shared by a datatype and its constructor is read as the type in an equation between types *(soundness)*.
- A match on a global name no longer redefines it in the branches *(soundness)*.
- Local definitions are compared with the values they captured, not by name *(soundness)*.
- Float literals are compared by their bits in patterns and equality, so `0.0` and `-0.0` differ and every NaN is one literal that no pattern selects. Only the primitive operations compare numbers *(soundness)*.
- A guard is left out only when its name is defined as true. A file without the prelude that uses `otherwise` has to define it *(soundness)*.
- Surrogate code points are not characters: the lexer and the Core refuse them, and `primIntToChar` treats them as out of range *(soundness)*.

Elaboration and termination

- No declaration is stored with an undetermined metavariable. This covers holes in datatypes, records, aliases, classes and instances, the kinds of their parameters, proofs found inside a branch, and universe levels behind a hole *(soundness)*.
- A signature must determine its own holes and implicit arguments; the body can no longer choose the statement. `x :: Id Bool _ True` is refused.
- An implicit argument that nothing determines is an error. Write `finToNat (FZ {Zero})` instead of `finToNat FZ` *(soundness)*.
- A recursive call is smaller only when the recursor of a datatype justifies it. Values of a type variable have no size; only parameters declared at a datatype or `Int` do *(soundness)*.
- `accRec` and `wellFoundedFix` are defined by `Acc.fix` and no longer unfold by `Refl`. Use `accRecEq` or `wellFoundedFixEq` for equations, `byRun` for closed tests, `measureFix` when `Refl` must unfold, and `accInduction` for recursion into `Prop`.

Modules, operators and commands

- Every command (`check`, `run`, `compile`, the REPL) refuses what the independent Core refuses, cannot read, or cannot finish within its step budget. Still unread: a match whose guards may all fail, an empty match whose equation needs an induction (`Id Nat n (Succ n)`), a `partial` local definition, and statements that compute with floats or arrays. Because of this, `check --trust` no longer lists `core limits` *(soundness)*.
- Two modules that declare the same name conflict, also for private helpers and behind qualified imports. The same module reached twice still loads *(soundness)*.
- A top-level declaration may not reuse the name of an existing binding, including one hidden by an import. Local shadowing is unchanged.
- A module signature without a definition is refused. The REPL still accepts one and waits for the body.
- Only the exact text of the standard prelude is trusted as the prelude, not any file called `prelude.amb` *(soundness)*.
- A prefix minus before a number is always the primitive negation, so an instance of `Neg` for `Int` or `Float` that gives another one is refused.

### Added

Kernel and Core

- `Prop`, an impredicative sort of propositions. A proposition eliminates into `Type` only when it has at most one constructor and its fields allow it.
- Definitional proof irrelevance, and erasure of proofs in `byRun`, `run` and compiled code.
- Identity types over any universe, with unique proofs. `J` and a match on `Refl` compute as soon as the two ends are definitionally equal, and eliminate into any universe or proposition.
- Quotients: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and the axiom `Quot.sound`. The carrier may be a proposition.
- Propositional extensionality, as the axiom `propext`.
- Definitional eta for functions. Function extensionality follows with `Quot.sound`. There is no eta for records.
- Accessibility and well founded recursion: `Acc`, `accRec`, `accInv`, `WellFounded` and `wellFoundedFix` in the prelude, over the kernel constants `Acc.fix` and `Acc.fixEq`.
- Structural recursion through a function field, as in `data Tree = Leaf | Branch (Nat -> Tree)`, also when the type of the field unfolds to a function.
- The independent Core checks every module, REPL declaration and REPL expression, including the bodies of `partial` definitions, and repeats every recorded run.
- The Core reads nested and named patterns, guards, matches at indices that are not variables, `case v of {}` on `Void`, recursive local functions, and recursive methods of instances.
- The Core computes the primitives on integers, characters, text, booleans and natural numbers, and `primIntFold`, when their arguments are known.

Language and library

- `wellfounded.amb`: recursion on a natural number measure (`measureFix`, `measureFixEq`, `MeasureLt`). `measureFix` uses no axiom and unfolds by `Refl`.
- Class methods may refer to earlier methods of the class and state laws about them. Every instance is checked against those laws.
- Class defaults are checked when the class is declared and may mention its parameters.
- A `case` on a quotient may use a variable or wildcard pattern.
- A hole may stand for the kind of a record or alias parameter that the declaration determines.

CLI

- `check --core` verifies with the independent Core, and `--core-steps <n>` raises the steps it may spend on one comparison.
- `check --trust` lists every axiom with the definitions that depend on it, including through types, records, classes and the prelude.

### Changed

- The evaluator behind `byRun` evaluates each global once per run. `check --trust` reports the unshared step count, which is the one the bound on the unrolling depth uses. A global that needs its own value fails at once.
- Comparing two terms looks at identical terms first, then at proof irrelevance, and only then unfolds definitions. Towers of proofs and recursive unfoldings that took more than half a minute check in seconds or less.
- The Core substitutes in one walk and computes integer operations before it passes them to a function.
- Powers of zero, one and minus one are immediate. In types, results above eight million binary digits and folds above a million rounds are left uncomputed; a run stops with an error.
- Core errors, termination errors and an exhausted step budget are reported as sentences in surface syntax, and one failure no longer hides another.

### Fixed

Soundness

- Variables that were both in scope could share a number, so that one was read as the other. This gave five closed proofs of `Void`. Binders now come from separate ranges.
- Comparing and substituting terms could confuse two variables of one pattern, so `Refl` proved `Id Nat (first p) (second p)`.
- A match on a value not known yet could take a later wildcard branch. It now waits, in types and in `byRun`.
- The Core read a wildcard branch last; now the first branch that fits counts everywhere.
- A match was called impossible because data contained itself inside a proof, or because two constructors of a proposition differ. Proofs of one proposition are equal, so neither shows anything.
- A proposition that shared its name with its constructor was taken for a proof, so `T Zero` equalled `T (Succ Zero)`.
- A run fact that the Core computes to false, or that is not closed, is refused.
- The REPL accepted eliminations of propositions into `Type` and annotated proofs that a module would refuse.

Checker

- `check` no longer hangs on a field type that applies a recursive function to a variable, on a match between a text and a list cell, on datatypes that share names with their proofs, or on proofs that reduce for ever.
- Integer patterns in a `Float` column are rounded before they are compared, and literals in nested patterns determine the type of their column without a signature.
- The literal of a named pattern at a primitive type is kept: `whole@1 -> 10` matched every number.
- A pattern variable repeated in one clause or branch shadows the earlier one in every form.
- An operator that a program declares has the meaning the program gives it, in every use.
- A constructor among the arguments of a pattern is read as one argument: `f (Pair Zero y)`.
- Recursion over `Acc` is accepted when another argument is matched too, and recursion after a branch with a nested pattern.
- Text operations compute in types on lists of known characters, and a text matches the constructors of lists.
- Proofs of one proposition agree when indices and ends are matched, inside functions, and inside stuck matches.
- A `case` with only a default branch is allowed on a proposition into any result, except on an indexed proposition with several constructors.
- `Acc.fix` and matches on proofs work with a qualified import of the prelude.
- Universe mismatches no longer swap `Expected` and `Actual`.

Compiler and runtime

- Compiled code prints floats as Haskell `show` does, including signed zero, infinities, NaN and subnormals.
- Compiled code matches a known text by its characters, where it could take the wrong branch.
- Some functions with two `where` blocks, and matches with a guard that always holds, no longer stop the compiler with an internal error.
- `run` and the REPL do not evaluate proofs and erase casts along identities, as compiled code does. A program that reads a field of an erased proof stops with an error, or is refused by the compiler.
- The end named by `Refl _ v` is computed only where it is used. A compiled program could hang on an unused one.
- `byRun` and `compile` accept a match on a proposition with one constructor when the branch does not use a data field that the index fixes, and `byRun` accepts expressions that mention a type.

Benchmarks

- `paper/benchmarks/exploit_hole2_positivity.amb` tests positivity again instead of a name clash, and a test pins the reason each `exploit_*.amb` file is refused. `bench_prime_kernel.amb` needs `--core-steps`.

## 0.1.0.0 -- YYYY-mm-dd

* First version. Released on an unsuspecting world.
