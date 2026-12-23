# Mechanising the paper in its own terms

Target: every definition and theorem of `metatheory.tex` as stated there. The
files in `LambdaP/Pure/` are a finished warm-up (untyped conversion, five fixed
type formers) and are superseded by `LambdaP/Full/`.

## Decisions

- Conversion is the paper's typed judgemental equality, one inductive over a
  judgement-form index so each metatheorem is one induction.
- Canonicity is proved by a partial equivalence relation on closed terms,
  indexed by deterministic weak head reduction. Equal interpretations of
  convertible types come from the fundamental lemma, so no injectivity or
  initiality is needed. The paper's statement is kept; its proof differs.
- Declarations of inductive families are data (closed telescopes), terms carry
  argument spines, and a constructor's telescopes are instantiated by
  simultaneous substitution.
- Marks on products, abstractions, applications, lets and constructor fields.
- Erasure targets `Basic.Expr`, so `Simulation.lean` is reused as it is.
- Partial constants, run facts and total definitions are entries of one ordered
  signature; translations substitute constants.

## Order

1. Full/Syntax: terms, spines, renaming, substitution.
2. Full/Signature: families, definitions, primitives, literals.
3. Full/Judgement: contexts, typing, typed conversion, spines.
4. Full/Metatheory: renaming and substitution lemmas (lem:substitution).
5. Full/Reduction: weak head reduction and determinism.
6. Full/Model, Full/Fundamental: thm:pure (consistency, disjoint constructors,
   canonicity, adequacy at observation types through quote).
7. Full/Erasure: erasability, erased bodies, runtime environment.
8. Full/Calculus: stratified signatures, T-ByRun, stages.
9. lem:witness, lem:typing, thm:adequacy, thm:conservativity, cor:iff.
10. prop:tight, prop:cycle, thm:omega (all with the real judgements).
11. thm:interp, thm:converse, thm:unroll. These speak of Lean's theory
    (Carneiro). Mechanise over an explicit formalisation and say which rules it
    covers.

Not mechanisable: adequacy for Lean's compiler (the paper does not claim it).

## State

Done and building, no sorry: Full/Syntax, Signature, Judgement, Metatheory,
Substitution (renaming, substitution, functionality: lem:substitution without
its erasure clause), Reduction (determinism), Examples (LazyNat typable, method
types and reduct checked).

## Model design (Full/Model)

- `El S A a b` = both typed at A, typed equality, and `S.rel a b`.
- `Interp univ : level -> type -> Sem`, head by reduction to a value with a
  typed equality. Universes refer to lower levels only.
- Declared types of a family are closed telescopes (params; params++indices;
  params++earlier ordinary args; plus earlier domains). `Reach` relates two
  substitutions along one. The data case asks for an interpretation of every
  declared type at every reached pair.
- DataRel and DataReal are inductives with a mode index (value, field list,
  function over a domain telescope), so recursion stays strictly positive.
- Then: uniqueness, PER and head-expansion laws, fundamental lemma, thm:pure.

Since then: Full/Model (interpretation, strictly positive) and Full/Laws
(closure under typed reduction, dependence on lower universes only, and
uniqueness of the interpretation) build with no sorry.

## Audit of the pure rules, 2026-12-23

- Family formation now checks the existence of every recursive target. The
  old implication was vacuous at an out of bounds member. Sort levels are
  indexed by context as well as syntax. Two occurrences of variable zero in
  different constructor contexts can have different levels. Declared and
  IndexUse describe precisely the obligations over the preceding signature.
- Literal tables have distinct labels. An unchecked duplicate could hide an
  open term. A default abbreviates a branch at every missing literal, so the
  rule retains its infinitary premise. Finiteness of dependencies for the
  union in thm:omega cannot simply be inferred by finite branching here.
  The kernel uses explicit closure and spine premises for substitution.
  Method types and computation already agree on fields then hypotheses.
- Full/Declarations gives ordered kernel signatures, first order paths,
  canonical inputs, typed total tables and their runtime restrictions.
  Full/Erasure and Full/Structural define the retained code, local absence
  checks, simultaneous kernel terms and calls inserted at uses of induction
  variables. Pure checks the runtime and kernel together in prefix order.
  Program.runs constructs the runtime from table restrictions.
- Examples.ordered checks the thunked family. Computation.iota is a typed
  recursive computation. Computation.pure_program and execution check a
  structural block and its six step run. Tables.checked, kernel and execution
  exercise a unary total table with a strict runtime restriction.
- Representation choices include natural literals, globally coded tags,
  consecutive block names, one motive level per elimination, and method
  lambdas with explicit field and hypothesis binders. The raw judgements
  allow arbitrary contexts and signatures. Use a checked signature and a
  formed context in metatheorems. Separate source cases without recursion,
  higher order primitive calls with their own costs, and the erasure part
  of substitution are still open. There is no derivation of Ordered from
  Pure yet. No claim about runs follows just from generating bodies.

Done since: Full/Families, DataLaws, InterpLaws (every interpreted type is a
partial equivalence closed under typed head expansion, telescopes and families
included).

## Next

0. Started: Full/Generation has Formed, IsType, context conversion of the
   newest variable, generation for products and IsType under instantiation.
1. Full/Presupposition: in a formed context, a derivable equality has both
   sides typed at its type, and the type of a typed term is a type. Needed
   because El asks for the typing of both closed instances, and the
   congruence rules (piCong, appCong, conCong, elimCong and the rest) do not
   carry it. Do not add premises to the rules instead: that would prove the
   theorems for a smaller system than the paper's. Needs generation for pi,
   context conversion through Judg.subst, and functionality for telescopes
   whose base changes (hs over ms in elimCong).
2. Full/Fundamental. Env is a partial equivalence on substitutions:
     nil; cons: Env G s s', Meaning i (A s) S, Meaning i (A s') S,
     Equal (A s) (A s') (sort i), El S (A s) a a'.
   typed a A:   for related s s', one S interprets (A s), (A s') and
                El S (A s) (a s) (a s').
   equal a b A: the same with El S (A s) (a s) (b s').
   fields:      the same entry by entry, following binds.
   The syntactic parts of El come from Judg.subst and Judg.functional.
   Semantic types of declared telescopes: choose Phi T as the unique S with
   Meaning T S, voidSem otherwise, which gives Tele from fields directly.
3. thm:pure from it; then plan items 7 to 11.
