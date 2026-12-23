# Mechanising the paper in its own terms

Target: every definition and theorem of `metatheory.tex` as stated there. The
files in `LambdaP/Pure/` are a finished warm-up (untyped conversion, five fixed
type formers) and are superseded by `LambdaP/Full/`.

**Current status, 2026-12-23.** Presupposition and the repair to primitive
tables are complete. The earlier counterexample now computes. The
fundamental lemma is in progress.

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

## Primitive trees, 2026-12-23

- The earlier failure of reduction in Full/PrimitiveAlias was an encoding
  error. The paper uses a table on trees. A key that included uniform
  parameters could distinguish an alias from its expansion.
- Full/Signature defines Skeleton, Tm.skeleton and Primitive.lookup.
  Judg.primCompute and Red.prim use that lookup. Parameters remain in
  terms and deep reduction preserves them. No premise was added.
- Full/Declarations checks totality on typed canonical arguments and
  asks for a typed canonical representative and a typed canonical output
  in the declaring prefix at every defined key. Runtime restrictions use
  the same lookup. Full/Trees proves Skeleton.value_inj, Canonical.lookup,
  Primitive.Restriction.agrees, Primitive.Checked.representative and
  Primitive.Checked.transport. The last theorem takes typed equality of
  arguments and uses functionality for the dependent result.
- Full/Tables checks the literal successor again. Full/PrimitiveAlias
  retains the unavailable prefix name and proves later_entry, converts,
  computes, related, realised, execution and empty_instance. The table
  uses classical membership of a key in the typed domain.
- The remaining primitive case needs to obtain a table entry and
  equality with its prefix representative for general witnessed inputs.
  The prefix typing cannot simply be applied to later spellings.

## Verification, 2026-12-23

The full build passed all 123 jobs with Lean 4.37.1. The axiom audit
of all 212 named declarations in the 17 new modules from Full/Prefixes
through Full/PrimitiveAlias found only propext, Classical.choice and
Quot.sound. No typing premises were added.

## Remaining work

The fundamental lemma, realisation of erasure, observation types and
decoding, thm:pure and the later calculus and Lean theorems remain open.
The order above lists the intended scope.

## Constructor parameters, 2026-12-23

Full/Model now records equality of each reduced constructor's parameter
spine with the parameters of the interpreted family in DataRel.value.
Full/Laws and Full/DataLaws preserve these witnesses under change of
interpretation, reindexing, symmetry, transitivity and expansion. All
previous model laws and both table examples build with this change.

## Open judgements and binders, 2026-12-23

Full/Instances defines Interpreted, Linked and SpineAt. A common
substitution supplies the type and two related substitutions supply
the endpoints. Linked.compute handles a typed computation equation
when the right side is interpreted. Full/Products and Full/Binders
prove formation, congruence, abstraction, application, substitution,
beta and local definition for both marks. Full/Identity and Full/JElim
prove identity congruence, reflexivity and elimination, including
Related.proof and Related.jEquation. Full/Literals proves Linked.litCase
and Linked.selection for the infinitary default premise.

## Induction on derivations and prefixes, 2026-12-23

- Full/Operations and Full/Interpret prove Judg.interpret by induction
  over all four forms and every constructor of Judg. It takes Operations
  for the declaring prefix in a fixed ambient signature. In particular
  computation by iota, primitive lookup, unfolding and both literal
  branch rules use the interpreted right hand side. Tm.deep_of_key
  suffices for the primitive computation rule.
- Full/TelescopeModel, Full/PrimitiveModel and Full/Fundamental prove
  Ordered.operations by induction on declarations. Two obligations
  remain for the full theorem. Family.Model asks for interpretation of
  formation, construction and elimination including their congruences.
  Primitive.Reads asks for deep evaluation with a common tree having a
  typed prefix representative, and comparison with each such spelling.
  Primitive.Checked.model derives the entire dependent primitive case
  from Reads and interpretation of the prefix.
- Ordered.literalModel discharges both obligations when there are no
  inductive families. This covers arbitrary ordered definitions and
  dependent primitive tables with argument types convertible to literals.
  Interprets.consistent and Interprets.canonicity give consistency and
  literal canonicity in any interpreted signature. Full/FundamentalExamples
  checks the open successor body, application, a transparent reference
  and an entry omitted by the runtime. This fragment is a milestone,
  not the general fundamental lemma or the erasure theorem.

## Family formation and constructors, 2026-12-23

- Full/FamilyInstance and Full/ChildTypes obtain Presentation from a
  checked family and interpretation of its prefix. Presentation.children
  checks all recursive domain tuples, Presentation.meaning interprets
  members at witnessed parameters and indices.
- Full/ChangeBase, ParameterChange, MoveRelation and MoveReal transport
  the underlying telescopes, indices and the two family relations under
  related parameter substitutions. Full/FamilyForm proves Presentation.same
  and Presentation.form for arbitrary mutual indexed declarations.
- Full/NodeFields proves Presentation.subtree for functional children
  and Presentation.fields for a complete argument tuple. Full/Node proves
  Presentation.nodeAt and Presentation.node including congruence. These
  discharge the first two fields of Family.Model. Elimination remains.

## Where it stands, 2026-12-23 (third pass)

The build passes, no sorry, standard axioms only (propext, Classical.choice,
Quot.sound). Full/Fundamental proves the induction over every rule given two
obligations.

1. `Eliminates` (Full/Eliminator): **proved for every family**, including
   recursive fields with domain binders and mutual indexed declarations.
   - `Presentation.eliminates` and `Family.Checked.model` (Full/Elimination)
     discharge the `family` obligation of `Ordered.operations`.
   - `Presentation.claim` is the induction over `DataRel` with the motive
     `Claim`: value mode is the eliminator statement `ElimAt`, field mode is
     `Ready` (every recursive child already satisfies `ElimAt`, for every
     related tuple of its domain arguments).
   - `Presentation.walk` (FieldWalk) applies the method to related fields,
     `Presentation.hypWalk` (Recursion) applies it to the recursion
     hypotheses. `hypotheses_reindex` (Reindex) rewrites the position-indexed
     hypotheses of the reduct into the order of the walk.
   - `Presentation.hypRelated` (HypothesisModel) relates the two hypotheses
     of a recursive field at the product over its domains: typing
     (`hypBody`), equality across the two parameter instances
     (`hypEqual`, `Judg.lamsCong`, `apply_domains_equal`), n-ary beta
     (`Steps.lams_apps`, `Judg.lams_apps_equal`), the binder read at the
     declaration (`hypBinder_subst`), transfer of a domain tuple between the
     instantiated and declared telescope (`Tele.ofInstance`), and
     `Related.tuples` (which now also hands the typed application pair to
     its test).
   - Changed definitions: none in the model. `Related.tuples` gained a
     premise on the test it receives (a typed pair), which only makes it
     easier to use. `Family.Checked.indexShape` and `ElimAt` moved files.
2. `Primitive.Reads` for signatures with inductive families: **not proved**.
   `Ordered.interprets` (Full/Interpretation) is the fundamental lemma with
   exactly this one hypothesis (`trees`, quantified over the prefix, as in
   `Ordered.operations`); `Ordered.consistent` follows. `Ordered.literalModel`
   still covers signatures without families and literal-argument tables.
   Needed for the general case, in order:
   - retrieve a `Presentation` for each family of a prefix from `Ordered V`
     and `Interprets V S R` (induction on `Ordered`, `Interprets` is monotone
     along `Extends`);
   - a substitution lemma for `DataPaths`/`FirstOrder`, which are stated over
     open contexts with `ordinaryContext p before` and must be read at the
     closed field values reached by `DataRel` (composition of
     `p.spineSub blank` with the substitution, and of `Sub.upN`);
   - an induction over `DataRel` (value and field modes) along `DataPaths`
     producing the prefix tree: literal leaves from `Related.literal`, nodes
     `con f j c p_U fields` with `p_U` the prefix spelling of the parameters,
     typed in the prefix by `Judg.con`, deep evaluation of both sides to
     S-canonical trees with a common runtime value, and the comparison clause
     for any other prefix tree with that value. Recursive fields with domain
     binders are excluded by `FirstOrder` (a product is neither a literal nor
     a data type), which needs the interpretation to separate `pi` from
     `litTy` and `data`;
   - assembly over the argument telescope, as `LiteralArgs.read` does for
     literals.

After these: realisation of erasure, observation types and decoding,
thm:pure, then the calculus theorems.

## Plain families, 2026-12-23 (fourth pass)

Proved, with the standard axioms only (propext, Classical.choice, Quot.sound):

- Full/PlainFamilies defines `Family.Plain` (no parameters, no indices, every
  constructor result empty, every argument retained and either the literal
  type, a member `data g j nil nil` of a plain family, or a recursive field
  without binders and with empty indices). `DataRel.read` is the induction over
  the model relation of such a family: related elements deep evaluate to one
  canonical tree, typed in the prefix, with a typed equality and a related pair
  to it. `Ordered.plainReads` lifts it over the declarations, so nested plain
  members are read by earlier families. `Canonical.plain_unique` says two typed
  canonical trees with one runtime value are equal in a plain signature (the
  parameters are empty). `PlainArgs.read` assembles the argument telescope as
  `LiteralArgs.read` does, and `Primitive.Checked.readPlain` is
  `Primitive.Reads` for primitives whose argument types are convertible to
  literals or to plain members.
- Full/PlainModel: `Ordered.plainModel` (the fundamental lemma with no
  hypothesis for ordered signatures whose families are all plain) and
  `Ordered.plain_consistent`.
- Full/PureKernel: for every interpreted signature `Interprets.disjoint` and
  `Interprets.dataCanonical`; `PureKernel` bundles consistency, disjoint
  constructors and canonicity at data; `Ordered.plain_pureKernel` and
  `Ordered.plain_canonicalTree` (a closed term of a plain member evaluates to a
  canonical tree and is convertible to it).
- Full/PlainExamples: the booleans, a total table `toLit` on them checked
  against the model of the earlier signature (which excludes a literal at a
  boolean argument), a record family holding a boolean and a literal, and the
  reading of a record value through the booleans. The booleans satisfy
  `PureKernel`, and canonicity at the booleans gives `false` or `true`.

Differences from the paper. Theorem thm:pure says consistency, disjoint
constructors, canonicity at Bool, and adequacy `u == quote_A(v)` at observation
types. The Lean statements cover the first three for plain signatures (and
consistency, disjointness and canonicity at data types for every interpreted
signature). Disjointness is stated at the type of the family, `Equal (con c ..)
(con c' ..) (data f j q ix)`. Canonicity at data types says a closed term
reduces to a constructor of the member, with arbitrary parameters; for Bool
(`PlainExamples.bool_canonical`) the constructor is `false` or `true`. The
adequacy clause is not proved: the model proves `Interprets` for relations
between closed terms only, and says nothing about runtime values, so the
realisation of erasure (`DataReal`, `piSem.real`, an induction over every rule
for erased terms) is still to do. No `quote` is defined.

Not proved, and why the general case is harder than the four steps of the
previous pass suggested. `Primitive.Reads` for families with parameters,
indices or fields of other types remains open and `Ordered.interprets` keeps
its hypothesis `trees` for those signatures.

1. Measure. A nested field relation `El (meaningOf B) B x y` is not a
   subderivation of the relation of its parent. The only structural handle is
   the interpretation derivation of the parent type, whose premises interpret
   the declared field types at every reached substitution. With parameters the
   parent derivation `Interp.data` is indexed by the parameters `p_c` of the
   weak head normal form of the type, while `FirstOrder` hands over a spelling
   `p` in the prefix and the model gives only `Related sort (data f j p_c ..)
   (data f j p_sigma ..)`, not a semantic relation of the two parameter
   spines. The plain fragment avoids both because its parameters are empty and
   nested types are closed, so the order of declarations is the measure.
2. Witnesses. `FirstOrder` is `forall n, DataPaths n`, and the witness
   `(f, j, p, ix)` of `DataPaths (n+1)` is chosen anew for every `n`. A proof by
   descent must fix a depth `N` at the root, large enough for the tree. That
   depth is not known before the tree is read, and the bound would have to be
   independent of the witnesses, which are chosen after it.
3. Separation. `DataPaths` also admits a recursive field with binders if its
   product is convertible to a data type. Interpretations of a product and of
   a data type can be equal as semantic types when both are empty, so the model
   cannot refute that conversion. Plain families exclude binders by definition.

A route for the general case is a closed semantic form of `DataPaths` carrying
the prefix spelling of the parameters, an induction over interpretation
derivations of the type, and a proof that two spellings of the parameters of a
type with an inhabitant are semantically related (a model law for parameters
that the current definition of `Interp.data` does not record). Without that law
the substitution lemma and `DataRel` induction of the previous plan do not
close.
