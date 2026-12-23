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

## Next

1. Partial equivalence laws (symmetry, transitivity, head expansion,
   realisers closed under equality) for every interpreted type, then for
   telescopes. Two additions to the model are needed for symmetry of families:
   `DataRel.value` must state the index condition for both field spines, and
   the data case of `Interp` must ask that declared recursive indices respect
   related substitutions.
2. The fundamental lemma over `Judg`, one case per rule.
3. thm:pure from it; then plan items 7 to 11.
