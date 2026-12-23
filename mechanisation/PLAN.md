# Mechanising the paper in its own terms

Target: every definition and theorem of `metatheory.tex` as stated there. The
files in `LambdaP/Pure/` are a finished warm-up (untyped conversion, five fixed
type formers) and are superseded by `LambdaP/Full/`.

**Current status, 2026-12-23.** Presupposition is complete. The proposed
fundamental lemma for the current model is false. See the checked
counterexample in Full/PrimitiveAlias and the blocker below.

## Decisions

- Conversion is the paper's typed judgemental equality, one inductive over a
  judgement-form index so each metatheorem is one induction.
- The attempted canonicity proof uses a partial equivalence relation on
  closed terms and deterministic weak head reduction. The paper uses
  conversion classes. That difference matters for primitive arguments.
- Declarations of inductive families are data (closed telescopes), terms carry
  argument spines, and a constructor's telescopes are instantiated by
  simultaneous substitution.
- Marks on products, abstractions, applications, lets and constructor fields.
- Erasure targets `Basic.Expr`, so `Simulation.lean` is reused as it is.
- The intended translation substitutes constants in a signature ordered by
  stages. Only the pure declarations have been implemented in Full.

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
- Uniqueness, the equivalence laws and head expansion are proved. The
  fundamental lemma and thm:pure remain open.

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
  of substitution are still open. Full/Prefixes now derives Ordered from
  Pure. Generating code alone gives no adequacy result.

Done since: Full/Families, DataLaws, InterpLaws (every interpreted type is a
partial equivalence closed under typed head expansion, telescopes and families
included).

## Presupposition, 2026-12-23

- Full/Prefixes proves Judg.extend, Ordered.checked and Pure.ordered. The
  last theorem checks a structural block in its common prefix and weakens
  each kernel derivation as the block is inserted. This closes the gap
  recorded in the audit above.
- Full/Scope, Telescopes, Variables, Formation and Motives derive scoping,
  transport of the right spine across equal bases, validity of constructor
  fields, and typed selection and application of motives.
- Full/BinderContext, FieldBinders, Hypotheses and Methods prove validity of
  every computed method telescope, including functional recursive fields.
  FamilyConversion and Conversions handle dependent right endpoints.
- Full/Presupposition proves Judg.presupposition for all four forms,
  Judg.regular for types of terms, and Judg.endpoints for both terms and
  their type. These use a formed context and a checked signature, as in
  the paper. The raw primitive rule alone does not check the argument
  telescope. Ordered supplies this fact. No rules were changed.
- Full/RegularExamples uses these theorems on open elimination, computation,
  a change of motive by local definition, a functional field, an ordered
  structural block and a primitive operation.

## Closing substitutions, 2026-12-23

- Full/Related proves symmetry, transitivity, expansion and conversion for
  Related, decoding at a universe, and Interp.chosen for the unique choice
  of meaning at an interpreted type.
- Full/Environment proves Env.symm, Env.trans, Env.lookup, Env.variable
  and Judg.instances. The two type instances in Env.cons share one meaning.
  Their level witnesses are local. Env.push uses one common universe, and
  Env.types derives the typed equality from the context formation proof.
  Judg.instances reads the type at a common base and the two terms at
  substitutions related to it. This separates the syntactic part of El.
  PrimitiveAlias.alias_env and alias_lookup exercise a nonidentity pair.

## Blocker for the proposed fundamental lemma, 2026-12-23

Full/PrimitiveAlias proves counterexample and empty_instance. Even a closed
erasable term of literal type in a checked pure program with a valid runtime
need not be related to itself in the current model.

1. Declare a singleton with a uniform literal parameter and no fields.
   The operation takes the singleton at zero and returns seven at every
   canonical typed input in its prefix. PrimitiveAlias.checked proves the
   complete table condition. The table is defined by classical membership
   in the required domain.
2. Declare a transparent alias for zero after the operation. Apply the
   operation to the constructor with the alias as its parameter. The
   parameter converts to zero. The argument is canonical and typed in the
   new signature (later_input). Every table checked in the old prefix
   must omit this raw input (prefix_omits), since the alias is unavailable
   there. The old totality check does not persist (not_total).
3. Red.deepCon normalises fields but keeps parameters verbatim. Red.prim
   therefore consults a missing entry. The closed term cannot step (stuck)
   or satisfy litSem (unrelated), despite its typing (typed).
4. The same term converts to seven by congruence and the original equation
   (converts). Its erasure returns seven at cost one (execution). This
   refutes the proposed reduction-based proof obligation. It gives no
   counterexample to the paper's thm:pure, which asks for conversion.

No typing rule, signature check, reduction rule or interpretation was
changed to exclude the example. The failed proof obligation must be
resolved before resuming the induction over Judg. A future proof needs
a justification of how the single table on canonical trees in the paper
is accessed when two representations differ in omitted parameters. A
table on arbitrary raw terms with totality only in its prefix does not
supply reduction at the later syntax. Keep the example as a regression
test for the distinction between conversion and reduction.

## Verification, 2026-12-23

The full build passed all 123 jobs with Lean 4.37.1. The axiom audit
of all 212 named declarations in the 17 new modules from Full/Prefixes
through Full/PrimitiveAlias found only propext, Classical.choice and
Quot.sound. No typing premises were added.

## Remaining work

The fundamental lemma, realisation of erasure, observation types and
decoding, thm:pure and the later calculus and Lean theorems remain open.
The order above lists the intended scope.
