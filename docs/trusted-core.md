# The trusted Core

Every module is checked twice. The elaborator turns source text into explicit
terms, and a separate checker, the Core, verifies them with rules of its own. This
page says what the Core checks, what has to be trusted, and what the two checkers
refuse. Lean is used as the point of comparison throughout.

- [How the gate works](#how-the-gate-works)
- [What the Core checks](#what-the-core-checks)
- [Axioms](#axioms)
- [Trust footprint](#trust-footprint)
- [Run facts](#run-facts)
- [Conversion](#conversion)
- [Matching](#matching)
- [Runtime erasure](#runtime-erasure)
- [Termination](#termination)
- [Known limits](#known-limits)

## How the gate works

`Core.Gate` runs on every module, every REPL declaration and every REPL
expression. It lowers the elaborated context into Core syntax and verifies it. The
lowering (`Core.Lower`) is not trusted. `Core.Syntax`, `Core.Check` and
`Core.Validate` form the checker, which uses de Bruijn indices and has no names.

Every failure is an error, whatever the module mentions. There are three kinds:

- the Core disagrees with the elaborator;
- the lowering cannot read a construct;
- a comparison used up its step budget (10000 steps, or the value of
  [`--core-steps`](cli.md#the-core-step-budget)).

A definition that only the elaborator has accepted is never let through, so
`check`, `check --core`, `run`, `compile` and the REPL refuse the same programs.

After a failure the gate goes on. A definition that the Core cannot read keeps its
type and loses its body, and a datatype loses only the constructor that cannot be
read. All failures are reported, except that only the first error inside one
definition is shown. Messages use surface syntax. A variable that the failing term
leaves free is printed as `_b` followed by its distance.

## What the Core checks

- Universes, dependent functions, identity types and explicit dependent matches.
- Datatypes: strict positivity, declaration order, the universe of each field, and
  which parameters are fixed.
- Termination, with an analysis that takes nothing from the elaborator.
- The elimination rule for `Prop`. A match on a proof may produce a non-proof only
  if the proposition is empty, or is not mutual and has one constructor whose
  non-parameter fields are proofs or occur directly among the result indices.
- The bodies of `partial` definitions, which are type checked and never unfolded.
- The signatures of the quotient constants and the axioms. The Core states these
  itself, so a module cannot add an axiom of its own.
- `Acc`, which must match its standard declaration before `Acc.fix` or `Acc.fixEq`
  is typed.
- The constructor order of the built-in `Bool`, `Nat`, `Maybe` and `List`.
- `byRun` facts, whose runs the Core repeats.

The elaborator checks most of this as well. In particular it repeats the datatype
part of the elimination rule, so that the error is readable
(`cannot eliminate proposition 'P' into Type`), and it rejects `Prop` where `Type`
is expected, as well as an unapplied type family used as a type (`List -> Nat`).

## Axioms

| Axiom | States | In conversion |
| :--- | :--- | :--- |
| `Quot.sound` | Related elements have equal classes | Never computes |
| `propext` | Propositions that imply each other are equal | Never computes |
| `Acc.fixEq` | `Acc.fix` equals its one-step unfolding | Never computes |

Apart from `byRun` facts, a closed identity whose sides are not definitionally
equal rests on one of these three. `Acc.fix` is a kernel constant that conversion
keeps stuck, and the trust footprint lists it too.

Consequences:

- A cast along an axiom stays stuck in the type checker. Canonicity therefore fails
  for closed terms that cast along `propext`, as in Lean.
- `byRun`, `run` and compiled programs erase casts to their base case and do
  compute, as Lean's compiler does. For `byRun` this is sound because, for a closed
  boolean, `J` along any identity equals its base case propositionally.
- None of the three identifies two data types. `Quot.sound` relates classes of one
  quotient, `propext` relates propositions, and `Acc.fixEq` relates two values of
  one type. A closed program therefore cannot obtain a proof of
  `Id Type Nat String` from them, and an open term that assumes one stays stuck and
  is not run.

`Classical.choice` is not available.

## Trust footprint

`ambiguos check --trust <file>` prints what the accepted file depends on:

- each axiom, `Acc.fix` included, with the definitions that use it;
- the `partial` constants;
- the `byRun` facts.

A name depends on an axiom when its type, value, witness, data or record
declaration, or the default methods of its class mention the axiom or another name
that depends on it. Dependencies are followed through the prelude, but only names
outside the prelude are printed.

The prelude is recognised by its exact text at the time the checker was built, not by
its file name. An edited prelude, or another file called `prelude.amb`, is treated
as an ordinary library and its use of axioms is listed.

## Run facts

`byRun e` evaluates a closed boolean with the strict evaluator and records the fact
that it returned `True`. The run never starts from an assumed hypothesis.

The footprint shows two numbers for each fact, for example
`unshared steps = 1044, k >= 1045`. The finite unrolling argument says that the fact
holds for every unrolling of the partial definitions to a depth `k` larger than the
number of steps. That argument is stated for a run that evaluates a global at every
use.

The evaluator actually evaluates each global once per run and shares the value, so
it counts two things. The work is what the step budget limits. The unshared steps
are what the run without sharing would have taken, and this can be exponentially
larger. Only the unshared count is used for the bound. The work is smaller whenever
a global is reused, nothing here proves that it bounds the depth, and no bound in
terms of it is claimed. Separate runs share nothing.

A global whose own body needs its value fails at once.

## Conversion

### Proof irrelevance

Two terms are compared in this order. Identical terms are equal. Two proofs are
equal exactly when their propositions are convertible. Only then are terms reduced
and definitions unfolded. A proof is thus never reduced in order to compare it. A
function into a proposition counts as a proof.

The Core decides what is a proof by inferring the type of the left term and checking
that its sort is `Prop`. If that fails, the terms are compared normally. The
elaborator reads types from its context, never guesses, and treats an unsolved
metavariable as not a proof.

Some comparisons have no type to offer, and these do not use irrelevance: the
constructor checks of `Core.Validate`, and the elaborator's value equality in case
splitting and in the lowering.

### Identity proofs

`J`, and a match with a `Refl` branch, contract when the proof is `Refl` or when the
two ends are definitionally equal. The proof itself is not reduced.

With an impredicative `Prop`, this rule admits proofs whose reduction never ends
(the term of Abel and Coquand), given `propext` or a hypothesis that identifies
inhabited propositions. Two rules contain them:

- irrelevance is asked before anything is reduced;
- the elaborator contracts a stuck `J` only when it can read that the result is data
  or a type.

One case remains: a proof given to a match on a one-constructor proposition that
produces data. The Core does reduce that proof, and a looping one ends in the
budget error. A nested run may spend at most half of the remaining budget.

### Primitive operations

The Core computes integer arithmetic and comparisons on literals. Of the operations
on floats it computes only the change of sign, and it does not compute those on
arrays. It says so when a check needs one.

### Budgets

The step budget applies to the Core only. The elaborator's own conversion is not
bounded by it.

## Matching

A match may leave out a constructor only if its indices clash with those of the
matched value as data: two different constructors, two different literals, or a value
that would be part of itself. The following are never read as a clash:

- two constructors of a proposition, since its proofs are equal;
- two types, since type formers are not injective;
- two classes of a quotient.

An equation between types never refines a variable unless its two sides are
definitionally equal. With an impredicative `Prop`, injective type formers would
give a closed `Void` (Hur's paradox). Unification that solves a metavariable is
inference, so it still decomposes types.

The Core has no rule for impossible matches: it asks for an alternative for every
constructor, and the elaborator has to supply a term that it can verify.

## Runtime erasure

A value is a proof when its type lives in `Prop`. The strict evaluator and the
native compiler never evaluate proofs, and a proof field takes no storage. So
`byRun` can succeed on a program whose only divergence is inside a proof. Lean's
compiler erases proofs in the same way, whereas Lean's kernel may unfold one.

- A match on a proof of a one-constructor proposition runs its only branch.
- A data field fixed by an index may be bound but not read. Given
  `data Holds :: Nat -> Prop where MkHolds :: (n :: Nat) -> Holds n`, the branch
  `MkHolds n -> n` is rejected by the compiler and fails in `run`, the REPL and
  `byRun` (`cannot inspect an erased value`). Return the index itself instead.
- Any other pattern, literal or primitive applied to a proof fails the run, so an
  erased proof never chooses a branch.
- A binder without a written type, or whose kind is unknown, is treated as data. The
  only effect is that its proof is evaluated.

## Termination

The elaborator (`TypeChecker.Termination`) and the Core (`Core.Termination`) decide
termination separately. The [language page](language.md#termination) gives the rules.
The elaborator looks at explicit parameters; the Core uses the size-change principle
for every group and includes implicit parameters.

An argument has a size only when its declared type, in weak-head form and before any
match refines it, is a datatype or `Int`. A value of a type variable has none, because
an equation between types may identify a small type with a large one.

A function field counts as a recursive field through the weak-head form of its type,
provided that the result is the datatype owning the constructor. A stuck computation
or a `partial` definition is not unfolded to find out.

## Known limits

These are refusals and missing features, mostly in places where Lean accepts the
program. They are not cases where the checker accepts a false statement.

**Conversion**

- No eta for `Unit` or for records: `(u :: Unit) -> Id Unit u Unit` is not provable
  by `Refl`.
- The elaborator does not know that a field bound by a case pattern is a proof. It
  does not identify two type-level matches that differ only there. The Core does.
- A comparison that exceeds the Core step budget is reported, not decided.

**Datatypes and universes**

- No nested inductive types: `data Rose = Node (List Rose)` is refused as not strictly
  positive.
- No universe polymorphism, and no cumulativity.
- No implicit arguments for the carrier, relation and endpoints of a quotient.

**Termination**

- A function field that returns a mutual partner, instead of the datatype that
  declares it, gives no decrease.
- There is no recursion on a measure given by the user. Use `wellFoundedFix`, or
  `measureFix` from [`wellfounded.amb`](../wellfounded.amb).
- A recursive method of an instance with parameters, such as
  `instance Depth a => Depth (List a)`, is not shown to terminate by the Core.

**Constructs the Core cannot read**

- A `partial` local definition. Move it to the top level. Total recursive local
  functions are read, and appear as `go in f` in messages.
- A local function inside a recursive local function that calls the outer one.
- A match whose guards may all fail.
- A match without branches on an equation that only an induction refutes, or on an
  identity between data that contain quotient classes.
- A statement that needs an operation on floats or arrays computed, other than the
  change of sign.
- In the REPL, a `case` without an explicit motive inside an unannotated lambda.

**Erased data**

- A branch that uses a data field fixed by an index type checks but is
  refused by `run`, `byRun` and `compile`. Lean accepts it.
- A proof passed to a `where` function without a signature is erased only if the type
  of the parameter is written.
