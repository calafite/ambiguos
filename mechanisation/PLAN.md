# Mechanising the paper in its own terms

Target: every definition and theorem of `metatheory.tex` as stated there. The
files in `LambdaP/Pure/` are a finished warm-up (untyped conversion, five fixed
type formers) and are superseded by `LambdaP/Full/`.

**Current status, 2026-12-24.** See the last sections for what is proved and what
is not. Earlier sections record the order of work.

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
  stages. Full has the pure declarations, `LambdaP/Stages/` the source calculus and the translation.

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
    covers. Not started here. See "Lean's own theory" at the end.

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
  Pure. Generating code alone gives no adequacy result. (Source cases and
  higher order calls were added later; see the sections with those names.)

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

## Fifth pass, 2026-12-23: statement of the pure theorem, readback, first order types

Proved (standard axioms only: propext, Classical.choice, Quot.sound):

- Full/Declarations. `FirstOrderWith S allFields Γ A` is the largest set of types
  closed under `FirstStep`: a type converts to the literals or to a member of a
  family and every retained field is again in the set, in the preceding field
  context. `FirstOrder` is the case `allFields = true`. The earlier encoding was
  `∀ n, DataPaths n`, which chooses the family anew at each depth. The paper says
  that along every finite path each type has a data or literal type up to
  conversion, so a type has one head. The two agree if data types are injective
  under conversion, which holds in the paper's system but is not derivable from
  the model for an empty type. `FirstOrderWith.paths` shows the new condition
  implies the old one at every depth, and `DataPaths` is kept to state that. The
  new condition is the paper's and the formal hypothesis on `Primitive.Checked`
  is the stronger of the two; no example or theorem changed.
- Full/Model. `Sem` has a head form `shape` (universe, void, literal, identity,
  product, family, other). Every constructor of `Interp` sets it. Nothing else in
  the model changed, and all laws of the model still hold.
- Full/Shapes. `Meaning.pi_shape`, `data_shape`, `lit_shape`, and the separation
  `Related.pi_not_data`, `pi_not_lit`, `data_not_lit`: a product is never related to
  a member of a family or to the literals, even when both are empty. With the
  fundamental lemma, `Interprets.pi_not_data` and `FirstStep.no_binders` say that
  at a self related environment no retained recursive field with binders has a
  first order type. This closes the third obstruction of the previous pass.
  `Related.dataParams` is the law of parameters in the typed form the model can
  give: if two members of families are related as types and the first has an
  inhabitant, they are the same member of the same family, and both parameter
  spines are typed equal to the parameters of the constructor which the inhabitant
  reduces to.
- Full/Statement. `retainedTree`, `CtorTree` (literals and constructors whose
  retained fields are trees, omitted fields arbitrary), `Observation`, `Decoding`
  (`quote (retained C) ≡ C : A` for typed constructor trees; an earlier draft
  quantified over every typed term with a ground erasure, which is wrong because
  an erased abstraction, application or local definition erases to its body),
  `Adequate`, `Realisation`, `PureTheorem`. Adequacy and realisation are stated
  for a program and a runtime which runs it (`Program.Runs`).
- Full/ReadBack. `DataReal.back`: a runtime value which realises a term at a
  plain member is the retained tree of a typed constructor tree convertible to the
  term. `Ordered.plainBack` lifts it over declarations. `Ordered.plain_adequate`:
  for a plain program, `Realisation` implies `Adequate`. `Ordered.plain_pure`
  assembles `PureTheorem` for plain programs from `Realisation`.
- Full/Quote. `quoteVal` decodes a runtime value of a plain signature and
  `plain_decoding : Decoding S A (quoteVal false)` for every `A`.
  `Ordered.plain_adequate_quote` concludes `u ≡ quoteVal false v : A`.
- Full/BoolAdequacy. A decoding at the booleans by hand, `bool_observation`,
  `bool_adequate` for the program of the booleans.

Not proved.

1. `Realisation` (lem:realisation, closed case) for any program. It is the
   induction over every typing rule for erased code with the realisation relation
   of the model (`piSem.real`, `DataReal`): closures at retained products, erased
   products, constructors and cases, the recursor bodies by induction on the tree
   with functional children, structural blocks, primitives through
   `Primitive.Restriction`, and the global bodies of `Program.Runs`. It needs a
   second induction as long as the fundamental lemma, over a context with a layout
   of retained variables. A simulation of kernel reduction by evaluation does not
   avoid it, because the values of closures are compared only through a logical
   relation. Hence `thm:pure` is proved here up to this lemma, for plain
   programs, and not at all for others.
2. `Primitive.Reads` for families with parameters, indices or fields of other
   data types, so `Ordered.interprets` keeps its hypothesis `trees` outside the
   plain case. What the attempt found:
   - Depth and witnesses: closed by `FirstOrderWith`, because the family of each
     type is chosen once.
   - Separation: closed by `Sem.shape`.
   - Spellings of parameters. A nested field type `Y` is interpreted by the premise
     of the derivation of its parent, at the weak head normal form of `Y`, and the
     first order witness spells its parameters otherwise, up to conversion. The
     induction on the derivation of the parent needs the premise derivations, so
     it works at the parameters of the weak head normal form `q`, while the
     semantic environments (`Parameters`, `Env`, `Locals`) which `Presentation`
     requires exist only at the witness spelling `p`. `Related.dataParams` gives
     `q ≡ p` as a typed equality, not a semantic relation, and the model records
     only typed equalities of parameters in `DataRel.value`. The relation of the
     instances of a declared type at `q` and at `p` (`Presentation.same`,
     `DataRel.move`) needs `SpineAt q q p`. A way to obtain it: record in
     `DataRel.value`, next to the typed equality `fieldsEqual p p₁`, that the
     declared types interpreted at the two bases agree at related substitutions
     (a coherence of two bases, stated with `Tele` and `Φ`, so not a relation on
     parameter types, which may live above the level of the family). It is
     provable where constructors are formed (`Presentation.nodeAt` has
     `SpineAt p p q`) and must be carried by the laws of `DataLaws`, `Laws`,
     `MoveRelation`, `MoveReal`, `Elimination`. This is a change of the model and
     was not attempted.
   - Indices. `Primitive.Reads` returns a tree typed in the prefix `U` of the
     primitive, because `Primitive.Checked.total` is about `U`. For a family with
     indices the type of such a tree is a member with the indices computed from its
     fields, and typing it at the argument type needs a `U` equality between two
     closed `U` terms, which the model gives only in `S`. It needs conservativity of
     `S` over `U` for closed equalities, which is not proved and is not a
     consequence of the interpretation. For unindexed families no equality is
     needed (the result indices are the empty spine). The paper states primitive
     tables on "ordinary first-order data (literals and algebraic data with all
     fields retained)" and says the decoding fails for arbitrary indexed
     families, so reading unindexed there is a possible repair of the paper's text,
     not a restriction made here: `FirstOrder` still accepts indexed families.
3. `Related.dataParams` and the head form are the only parts of the general case
   which are proved.

Where the paper's text should change.

- Sec. Adequacy: say that a type on a path has one data or literal head up to
  conversion (injectivity of type formers), as `FirstOrderWith` does.
- Sec. Pure declarations: the table is on canonical trees typed in the signature in
  which it is declared; later signatures need conservativity for indexed data, or
  the text should say unindexed.
- Thm. pure: `quote_A` is required of a decoding on typed constructor trees, not on
  terms whose erasure is a tree. An erased abstraction `λ^0x. true` or an erased
  application erases to a tree. The paper already says "typed constructor tree".
  For plain data the decoding exists and is `quoteVal`.
- Thm. pure says canonicity at Bool; the formalisation proves canonicity at every
  member of every family (`Interprets.dataCanonical`).


## Realisation, 2026-12-23

- Full/RealLayout defines Real, Extra, Supplies and RealTerm. A layout slot
  admits code under any number of later runtime binders. Supplies.keep
  and Supplies.drop prove the two binder extensions. RealTerm.closed,
  Real.equal and Real.convert use the empty instance and the fundamental
  lemma in the ambient signature. Successful erasure suffices in these
  results. No changes to the rules or model.
- Full/RealProducts proves the closure and dropped product tests in both
  directions, RealTerm.lam, RealTerm.app and RealTerm.letE. These hold for
  all interpreted signatures, including arbitrary dependent products.
- Full/RealCases proves RealTerm.jElim, select_erased and RealTerm.litCase.
  The proof uses the semantic endpoints of an identity, and the actual
  runtime literal in the explicit branch and fallback cases.
- Full/RealSpines gives realised dependent tuples, open field realisation,
  evaluation of argument tuples and lookup in a nonbinding telescope.
- Full/RealNodes proves RealTerm.con and PlainWorld.node at plain
  members. Values.nodeFields handles ordinary fields and direct recursive
  children of any member of the same mutual family.
- Full/RealTrees proves Judg.treeTest for canonical outputs and Values.read
  for dependent argument tuples. The latter uses plain readback at each
  instantiated argument type, including aliases.
- Full/RealPrimitive proves Ordered.primitivePrefix, PlainWorld.primitive
  and RealTerm.prim. Runtime restrictions may omit arbitrary entries.
  A successful run selects the same output at a typed prefix representative.
- Full/RealInduction gives Judg.erased for every rule and PlainWorld.closed.
  This reduces closed realisation for plain programs to two operations,
  Globals and Recursors. Globals.name uses unfolding in the final model.
- Full/RuntimeCalls proves inversion of evaluation through generated applications, global lookup and chains of abstractions (Invoke.apps, global and binders), and the tuple and binder lookup equations.
- Full/RuntimeBranches proves method argument inversion (RealFields.methods), selection and branch entry (select_table and Invoke.branch), and recovery of the fixed arguments and direct child under any fresh extension (RunsTo.child).
- Full/RealFeed introduces Feed for application to code in a branch. Feed.run uses closure tests at evaluated arguments. calls_plain and fieldSlots_plain compute both layouts for arbitrary plain constructors.
- Full/RealArguments proves Prepared.fields and Prepared.hyps. The latter reads the motive and the child from their de Bruijn positions under preceding hypotheses, and supplies recursive calls under every extension.
- Full/RealMethod proves Prepared.method at the actual methodType and elimReduct and Prepared.node by typed iota and congruence. Branches isolates the runtime action of one branch for reuse with structural definitions.
- Full/RealRecursors proves DataReal.calls by simultaneous induction over realised trees, PlainWorld.recBranches by evaluation of recBody, and PlainWorld.recursors. The Recursors hypothesis of Judg.erased is now discharged, including mutual families with arbitrary motives, methods and result types. Only Globals remains for closed realisation.
- Model change for structural methods. A method may have been typed through
  conversion before a lambda is stripped. Sem.parts at products records
  TypePath (a chain of typed conversions) for the domain and the fibres at
  witnessed arguments. piSem.convert establishes invariance. The previous
  tests of terms and runtime values are unchanged. The full build passes
  all 251 jobs after this change.
- Full/RealConversion proves TypePath.products for converted products at typed arguments and Judg.lambdaView for abstractions typed through conversion in a prefix.
- Full/RealStrip proves Feed.strip by peeling the method lambdas, converting the slot realisers using TypePath.products, and applying Judg.erased to the residual body. This handles delayed uses under closures.
- Full/RealRenaming proves erasure respects layout renamings, including stripped bodies under the extra major premise. plain_marks checks that the block compiler strips precisely the slots used in Feed.
- Full/RealBlockBranch proves Block.Loaded.branches for the actual compiled branch table in the prefix. It reads the original method derivation under the major premise and inserts all field and recursive slots at the correct depths.
- Full/RealFixed proves Judg.fixedBinders at mixed retained and dropped fixed arguments and Judg.elimView exposing the method and motive derivations under the major premise.
- Full/RealBlock proves Block.Loaded.member. Each compiled global realises its checked kernel term at its declared type, by fixed argument introduction and DataReal.calls for the major premise.
- Full/RealTables proves simultaneous lookup of kernel and runtime bodies in Program.block, preservation of earlier entries, Extends.block and Program.Matches.loaded.
- **Closed realisation and thm:pure for plain programs are proved.**
  Full/Realisation proves Pure.globals by induction over prefixes and
  Pure.realisation and Pure.plain_pure for every Pure P with all families
  plain and any R. Their conclusions are the original Realisation P R
  and PureTheorem P R in Full/Statement. The runtime agreement premise
  is the one inside Realisation and Adequate. No typing, declaration,
  erasure, evaluation or theorem premises changed.
- Full/RealExample gives Pure.plain_quote and a nonvacuous test. Computation.sound instantiates PureTheorem and Computation.seven turns the existing six-step recursive execution into a typed equality with literal 7. The main theorem, realisation, global and recursor cases, structural member and product inversion were checked with #print axioms (only propext, Classical.choice and Quot.sound).

## General trees, nesting of ordinary declared types

- Model change. Sem.nest records a well-founded Nest of the declared types
  instantiated at witnessed local spines. For a family, familyNest is shared
  by all its members and all indices. Direct recursion is handled separately.
  Presentation.nest proves invariance under changing the parameters. Interp.unique
  proves independence of the choice of semantic types. Thus a nested field can
  be visited at the first-order witness's own spelling by descending in Nest,
  even when weak head reduction originally used a different spelling. No
  change to DataRel, the value tests, the calculus, or theorem hypotheses.
  Full build passed (269 jobs).
- Full/TreePaths proves Focus.head, Trail.head, Trail.ordinary and Trail.recursive. They instantiate the open first-order path at a closing prefix substitution and extend that substitution by each ordinary field.
- Full/TreeOrder defines ReflectsIndices for two closed index tuples already typed over the same prefix parameters. DataRel.direct exposes a spelling-independent induction for direct children and Below.field supplies the ordinary-field induction. Focus.no_product excludes functional fields on a first-order path.
- Full/TreeFields proves Seen.visit for ordinary fields, Presentation.directField for a direct child under two field substitutions, and Trail.direct for eliminating the nonempty domain case.
- Full/TreeWalk proves Presentation.readFields for arbitrary dependent field telescopes on a first-order path. It builds the prefix spelling, both ambient deep reductions, and comparison with any third witnessed spelling, retaining even the dependent field bases.
- Full/TreeNode proves Presentation.recompute, linkTree and readNode. TreeWorld.constructor isolates the exact index reflection used to type the new constructor in the prefix. Comparison with any other canonical spelling uses the law of parameters and semantic fields, without reflection.
- Full/TreeRead proves TreeWorld.read for arbitrary first-order instances via Nest and DataRel.direct. Head determinism permits revisiting the same fields at a different parameter spelling (TreeWorld.revisit). The sole remaining side condition is ReflectsIndices.
- **Full/TreeTables proves TreeWorld.trees**, exactly Primitive.Reads on the original telescopes under ReflectsIndices, including the comparison with every prefix spelling. Ordered.modelOfReflection reduces the general fundamental lemma to closed index reflection. Ordered.unindexedModel and Ordered.unindexedKernel are unconditional for unindexed signatures. Their families may have arbitrary parameters and arbitrary checked fields, including functional children. No restriction on first-order judgement or signature formation was introduced.
- Full/TreeSeparation proves Judg.separates. Canonical terms typed in the prefix distinguish runtime trees in any ambient interpretation of that prefix. This uses no reflection assumption.

## Readback at every observation type, staged models (sixth pass, 2026-12-23)

Standard axioms only (propext, Classical.choice, Quot.sound). No rule, model definition or
theorem premise of an earlier result was changed.

Proved.

- Full/ObsPaths. `Obs S A`: a closed instance of `FirstOrderWith S false`, the observation
  condition of the paper (retained fields only). `ObsTrail` is `Trail` for it, with
  `Obs.head`, `ObsTrail.head`, `ObsTrail.ordinary`, `ObsTrail.recursive`.
- Full/Readback. `Interprets.readback`: in any ordered signature with a model
  (`Interprets S S R`), a runtime value which realises a closed term at an observation type
  is the retained tree of a typed constructor tree convertible to the term. The family may
  have parameters, indices, omitted fields (kept as the terms they are), mutual members and
  functional children which are omitted. Proof: strong induction on the size of the value
  (`Readback.out`), with `DataReal.read` (induction on the realisation of a field tuple,
  building `Sides` and `fieldsEqual` over the dependent telescope), and `DataReal.readValue`
  (typing and conversion of the rebuilt constructor through `con_right`, `conCong`,
  `dataCong`; the parameters of the reduct are kept, the indices are converted through the
  relation `Spines` recorded in the model). A retained recursive field with binders is
  excluded by `Obs.not_pi` (no product is an observation type), as the paper says.
- Full/Adequacy. `Ordered.adequate_of_model`: `Realisation P R` implies `Adequate P R` for
  every program with a model, at every observation type and for every decoding.
  `Ordered.unindexed_adequate`, `Ordered.unindexed_pure`: the same with the model of
  `Ordered.unindexedModel`, so only `Realisation` is assumed. Wrappers over `Pure P` in
  Full/Staged: `Pure.pure_of_model`, `Pure.unindexed_pure`, `Pure.literalTables_pure`,
  `Pure.plain_adequate` (the plain case, no premise, through the general theorem).
- Full/Staged. Models with no hypothesis on indices:
  `Ordered.literalTablesModel` (every table has only literal arguments, any families, indexed
  or not, any definitions, any order), `Ordered.noPrimitivesModel`, their kernels and
  `literalTables_pure`, `noPrimitives_pure` (kernel plus adequacy given `Realisation`).
  `Early` is an inductive order: a table needs that no indexed family has been declared yet;
  all other declarations are free. `Early.model` is the fundamental lemma with the reflection
  empty by construction (the prefix of a table is unindexed).
- Full/IndexedExamples. The length indexed lists form an `Ordered` signature, not
  `Unindexed`, whose `PureKernel` holds (`vec_kernel`, `vec_consistent`). `tableThenVec`: the
  booleans, a table on them (`toLit`), then the indexed lists; it is `Early`, not `Unindexed`,
  not `LiteralTables`, and has `PureKernel` (`tableThenVec_kernel`).

What each model theorem covers (any order of declarations unless stated).

| class | theorem | hypothesis left |
| --- | --- | --- |
| all families unindexed, any tables | `unindexedModel`, `unindexedKernel` | none |
| any families, tables with literal arguments only | `literalTablesModel` | none |
| any families, no tables | `noPrimitivesModel` | none |
| every table declared before every indexed family (`Early`), tables over any unindexed data | `Early.model`, `Early.kernel`, `Early.pure` | none |
| indexed family declared before a table which reads data (the paper's order: families, tables, definitions, when some family is indexed) | `modelOfReflection` | none, by `Ordered.reflects` |
| **every ordered signature** | `Ordered.model`, `Ordered.kernel`, `Pure.pureTheorem` (Open/PureTheorem) | none |

The statement `Interprets S S R` depends on the signature value, not on the order of the
declarations, so a program of the paper's order (families, tables, definitions) is covered by
`Early` whenever its declarations can be re-listed with every table before every indexed
family and each declaration still checks in its smaller prefix. This is not needed any more: the
last row of the table covers every order.

Not proved.

1. `Realisation` outside the classes proved in steps 1 to 5 below. `Pure.literal_realisation` covers
   every family (step 4 removed the restriction to recursive fields without binders), with tables
   on literals or no tables. Step 5 adds tables over data for unindexed families and for the early
   order. **Closed since 2026-12-23**: `Pure.realised` holds for every pure program, see "Tables over
   data after an indexed family". The rest of this item is history.
   Outside those classes the closed form of thm:pure is: kernel claims unconditional for the
   classes above, adequacy conditional on `Realisation P R` (`Ordered.adequate_of_model`,
   `unindexed_adequate`, `literalTables_adequate`).
2. A decoding for families other than the plain ones. `Adequate` quantifies over every
   decoding, so nothing is assumed, but only `plain_decoding` constructs one. The paper claims
   a decoding for Bool and Nat, which are plain. For lists and pairs a decoding is a uniqueness
   theorem (two typed constructor trees with one retained tree are convertible); it is false
   with omitted fields, as the paper says, and was not proved for dependent fields.
3. `ReflectsIndices` for indexed families together with a table over data.
   Definition elimination is not the missing step. For the prefix `U` of a table `o` in the
   ambient signature `S`, the reflection says that a closed conversion between `U` terms in
   `S` is a conversion in `U`, and `S` contains `o` itself and every later family and table.
   Eliminating definitions removes only definitions. The conservativity needed is that of the
   whole tail of the signature, tables included, over closed index conversions of the prefix.
   Not mechanised, and no proof or counterexample is given here. The paper's text on tables
   ("ordinary first-order data") is met by the unindexed and literal classes above.
4. Definition elimination (the first assertion of lem:substitution): done since, `Stages/Definitions`.

Where the paper's text should change.

- Sec. Adequacy: the decoding is needed only to state the theorem. Say that adequacy holds
  for every decoding, and that the retained tree of a constructor tree determines it exactly
  for families with all fields retained (a statement about uniqueness of constructor trees),
  as for Bool and Nat.
- Thm. pure and App. pure: the proof of the kernel claims uses no tables on indexed data.
  State the tables as ranging over literals and unindexed algebraic data, or add the
  conservativity of the later declarations over the indices of the prefix.

## Realisation beyond plain families, step 1: erased fields (seventh pass, 2026-12-23)

Names in steps 1 to 3 are those of the time. Step 4 renamed `FlatWorld` to `ModelWorld`, removed its
`flat` field, removed `Flat.fieldType`, and replaced Full/FlatPure by Full/LiteralPure (the theorems
`Pure.flat_*`, `Pure.shallow_*` and `Pure.direct_*` are subsumed by `Pure.literal_realisation` and
`Pure.pure`).

Standard axioms only (propext, Classical.choice, Quot.sound). No typing, declaration, reduction,
erasure or evaluation rule changed, and no model definition changed.

Proved.

- Full/PlainFamilies: `Arg.Direct`, `Family.Direct`. A direct family has no parameters, no indices,
  empty constructor results, ordinary fields with closed types (`Scoped 0`, any mark, any type
  including function types) and recursive fields without binders and with empty indices.
  `Family.Plain.direct`.
- Full/RealSpines: `DirectWorld S R` (ordered signature, model, every family direct) replaces
  `PlainWorld` in all lemmas which do not read data; `PlainWorld.toShallow`. `Fielded` is a realised
  field tuple in which an omitted entry is only typed; `RealFields.fielded` reads it from the
  erasure in `.fields marks` mode.
- Full/RealNodes: `FlatWorld.data`, `Fielded.nodeFields`, `FlatWorld.node`, `RealTerm.con` for
  direct families (omitted ordinary fields, omitted direct children).
- Full/RealFeed: `Feed` has a second step `skip` for an erased product. `keptSlots`, `reqSlots`
  replace the plain slot lists; `fieldSlots_keptSlots`, `calls_reqSlots`, `keptSlots_zero`.
- Full/RealArguments: `Prepared` has `erased` and `erasedChild`; `Prepared.fields` and
  `Prepared.hyps` separate the kernel position of a field from its position in the runtime tuple
  (`pos`, `rs`, `n`). Full/RealMethod, RealRecursors: `DataReal.calls` now needs the typing of the
  field spine, because an omitted recursive field carries no typing in `DataReal`
  (`Judg.fields_cons_inv`, `CasesAt.elimTyped`). Full/RealStrip, RealRenaming, RealBlockBranch,
  RealBlock: `Feed.strip` and `slot_marks` use the marks of the slots, so omitted method binders are
  stripped as erased abstractions.
- Full/RealPrimitive: `PrimitiveReads` and `RealWorld` (a `FlatWorld` with a reading of the tables).
  `PlainWorld.reads` (tables over plain data, as before) and Full/RealLiteral `Literal.reads`
  (tables whose arguments are literals, any result which is a canonical tree of a direct family).
  `Judg.realTree` realises canonical trees of direct families.
- Full/Realisation: `Pure.realisation_of_world`; `Pure.realisation` is now its corollary.
- Full/FlatPure: `Pure.direct_realisation` and `Pure.direct_pure` (corollaries of the shallow theorems of step 2): for every pure program whose
  families are direct and whose tables take literals, `Realisation P R` and `PureTheorem P R`, with
  no other hypothesis (the model is `Ordered.literalTablesModel`). `Pure.direct_pure_noPrimitives`.
- Full/DirectExamples: a record with an omitted literal and a retained literal, a projection by
  elimination, its erased code run to the retained literal, `projection : Reduces program.sig body
  (.lit 5) .litTy` obtained from `Pure.direct_realisation`, and `sound : PureTheorem`.

Differences from the paper. None in statements. The class covered is direct families, with tables
over literals or no tables; tables over data still need `PlainWorld` (all families plain) and are
not covered for families with erased fields.

Not proved at this step: parameters, dependent field types, indices, functional children, and tables
over data in the presence of such families (parameters and dependent field types: step 2).

## Realisation beyond plain families, step 2: parameters and dependent field types (2026-12-23)

Standard axioms only. No typing, declaration, reduction, erasure or evaluation rule changed, and no
model definition changed. Theorems of step 1 are kept as corollaries.

Proved.

- Full/PlainFamilies: `Arg.Shallow`, `Family.Shallow`. A shallow family has any parameters, no
  indices, empty constructor results, ordinary fields of any type (depending on the parameters and
  the earlier fields) with any mark, and recursive fields without binders and with empty indices.
  `Family.Direct.shallow`, `Family.Plain.shallow`.
- Full/RealSpines: `FlatWorld` replaces `DirectWorld`; `Interprets.fields` (the fundamental lemma
  at a closed field judgement) moved there from RealArguments.
- Full/RealNodes: `Shallow.fieldType` (a binder free child has the type of the family at the
  parameters), `Fielded.nodeFields` with a length index for the context, `FlatWorld.data`,
  `FlatWorld.node` and `RealTerm.con` at parameters `p` (the meaning of the data is read at the
  typed parameters instead of the empty tuple).
- Full/RealArguments: `Works`, `Prepared` carry the parameters `p` and the declaration substitution
  `l`; `Prepared.fields` takes the declared type of a field through `Agrees` (the field type is
  `t.subst l` for an ordinary field and `data f j p nil` for a child); new `Prepared.typed`.
- Full/RealMethod: `Prepared.method`, `Branches`, `FlatWorld.conEqual`, `Prepared.node` at
  parameters `p`. The constructor reached by the run has parameters `p₁` which may differ from the
  type's parameters `p`; `conEqual` proves the scrutinee convertible to the constructor at `p` from
  the equality of parameters in the data relation (`Judg.conCong`), so no hypothesis on parameters
  is added.
- Full/RealRecursors, RealBlockBranch, RealBlock: `RealClaim`, `DataReal.calls`,
  `FlatWorld.recBranches`, `FlatWorld.recursors`, `Block.Loaded.branches` and the block lemma
  take `p` (and `B.params.shift` for blocks); `FlatWorld.rel`.
- Full/FlatPure: `Pure.shallow_realisation`, `Pure.shallow_pure`,
  `Pure.shallow_pure_noPrimitives` (hypotheses: every family shallow, tables on literals or no
  tables).
- Full/ParamExamples: lists over a type parameter, a fold by recursor (head or zero), its erased code
  run to `7`, `fold : Reduces program.sig body (.lit 7) .litTy` from `Pure.shallow_realisation`,
  `sound : PureTheorem`, `not_direct : ¬ listFam.Direct`.

Hypotheses which remain for the class "shallow families, tables on literals or no tables":
none besides the shape of the families and tables. Tables over data still require plain families.

Differences from the paper. None in statements.

Not proved at this step: indices, functional children (recursive fields with binders).

## Realisation beyond plain families, step 3: indexed families (2026-12-23)

Standard axioms only. No typing, declaration, reduction, erasure or evaluation rule changed, and no
model definition changed. The theorems of steps 1 and 2 are corollaries and keep their names.

Proved.

- Full/PlainFamilies: `Arg.Flat`, `Family.Flat`: recursive fields have no binders; parameters,
  indices, constructor results, field types and marks are arbitrary. `Family.Shallow.flat`.
- Full/RealSpines: `FlatWorld` replaces `ShallowWorld` (field `flat`); `RealFields.typed`.
- Full/RealNodes: `Flat.fieldType` (a binder free child has type `data f j p (ix.subst l)`),
  `FlatWorld.node` and `RealTerm.con` at the constructor indices `resultIndices f F C p a`. The
  typing of the indices comes from `Family.Checked.result_fields` and the child indices from the
  typing of the child (`Judg.dataInv`). `RealTerm.con` and the canonical trees (`Judg.realTree`)
  need no hypothesis on indices.
- Full/RealArguments: `Works` and `Prepared.child` carry the index term; `Prepared.hyps` threads
  `Inside`, `Agrees` and the tuple substitution, as `Presentation.hypWalk` does in the model, and
  uses `hypBinder_subst` to convert the index of a child in the method scope to its declaration
  scope.
- Full/RealMethod: `Prepared.method` at `resultAt ms j (resultIndices f F C p a)`;
  `FlatWorld.conEqual` converts the scrutinee to the constructor at the indices of its type with
  `Judg.dataCong` from the semantic index spines of the data relation; `Prepared.node` moves the
  realiser of the branch from the motive at the constructed indices to the motive at the indices of
  the scrutinee (`Presentation.spine`, `CasesAt.result`).
- Full/RealRecursors: `RealClaim` and `DataReal.calls` at arbitrary indices (the function mode reads
  `ix.subst b`), `CasesAt.elimTyped`, `resultAt_subst`, `FlatWorld.recursors`.
- Full/RealBlockBranch, RealFixed, RealBlock: structural blocks over indexed members. `Block.outerBy`
  (the layout under `n` erased binders), `Block.Loaded.branches` with `n` index binders,
  `Judg.elimView` at arbitrary indices, `Block.indexBinders`, `Block.last` (the major premise over
  the indices), `Block.kernel_eq` (kernel = fixed binders, erased index binders, last binder),
  `Block.Loaded.major` and `Block.Loaded.member` for every member.
- Full/FlatPure (renamed from ShallowPure): `Pure.flat_realisation`, `Pure.flat_pure`,
  `Pure.flat_pure_noPrimitives`; the shallow and direct theorems are corollaries.
- Full/VecExamples: the length indexed vectors of `IndexedExamples`, a fold with a motive depending
  on the index, its erased code run to `7`, `fold : Reduces program.sig body (.lit 7) .litTy` from
  `Pure.flat_realisation`, `sound : PureTheorem`, `not_shallow`.

Hypotheses which remain for the class "flat families, tables on literals or no tables": none besides
the shape of the families and tables. Tables over data still require plain families.

Differences from the paper. None in statements.

Not proved at this step: functional children (recursive fields with binders).

## Realisation beyond plain families, step 4: functional children (2026-12-23)

Standard axioms only (propext, Classical.choice, Quot.sound). No typing, declaration, reduction,
erasure or evaluation rule changed, no model definition changed, and no premise was added. The
hypothesis `Family.Flat` is removed: `ModelWorld` (renamed from `FlatWorld`) has two fields, the
ordered signature and its model.

Proved.

- Full/RealChildren: `RealArgs` (realised arguments of a marked telescope at a closing substitution,
  the realisation counterpart of `Tele`), `Applied` (successive application of a closure value),
  `RealArgs.shape/runtime/tele`, `Real.clos`, `DataReal.applied` (applying the closures recorded by
  `DataReal.function` to realised arguments gives a function value at the remaining domains),
  `pis_subst_chain`, `pis_inst`, `childType_pis/cons/inst/empty` (the type of a function field as a
  product whose codomain is an instance of a term under the binders), `ModelWorld.data` (moved from
  RealNodes), `Real.function` (a realised function field has the closure test of the model, by
  induction on the domains with `Real.apply`, `Real.skip`) and `DataReal.function` (the converse,
  with `Real.closure`, `Real.erased`).
- Full/RealHypotheses: `Invoke.applied`, `Extra.pushAll`, `Invoke.leaf` (the generated call of a
  function field applies the child to the runtime arguments and then calls the recursor),
  `Real.lamsClosure` (an abstraction over retained domains realises a product over a marked
  telescope given a leaf at every tuple of realised arguments), `Tele.toInstance`, `hypType_eq`,
  `hypResult` and `Presentation.hypReal` (the closure of the recursion hypothesis of a function
  field realises the kernel hypothesis `hypLam`, by the typed n-ary beta `Judg.lams_apps_equal`).
- Full/RealFeed: `reqSlots` and `calls_reqSlots` for any list of domains
  (`childCall ... (ds.filter Prod.fst).length`), without a flatness premise.
- Full/RealArguments: `ChildLeaf` (the child applied to realised arguments, run by its closures, is
  a child at which the recursor satisfies `Works`); `Prepared.child/erasedChild` for any domains;
  `Prepared.hyps` threads `Locals` as `Presentation.hypWalk` does and uses `Presentation.hypTyped`
  and `Presentation.hypReal`. `Prepared.fields` and `Prepared.typed` read the field type through
  `Above.child`.
- Full/RealRecursors: `RealClaim` has a function mode quantified over realised arguments;
  `DataReal.calls` proves it by the induction over `DataReal`, including `keptArg` and
  `droppedArg`.
- Full/RealNodes: `Fielded.nodeFields`, `ModelWorld.node`, `RealTerm.con` without a flatness premise.
- Full/LiteralPure (replaces FlatPure): `Pure.literal_realisation` (`Realisation P R` for every pure
  program whose tables take literals), `Pure.pure` (`PureTheorem P R`), `Pure.pure_noPrimitives`.
  The wrappers for flat, shallow and direct programs are removed; their examples use the new theorems.
- Full/LazyExamples: the thunked naturals of Full/Examples (`LS : (Unit -> LazyNat) -> LazyNat`),
  a fold with the methods `LZ => 7` and `LS g ih => ih unit`, its erased code run to `7`,
  `fold_one : Reduces program.sig body (.lit 7) .litTy` from `Pure.literal_realisation`,
  `sound : PureTheorem`, `not_flat`.
- Full/WExamples: a W type with a function field from the literals, with the binder retained and
  omitted (`wFamily true`, `wFamily false`), the same fold, `fold_node`, `sound`, `not_flat`.

Differences from the paper. None found: erasure and evaluation lose nothing at functional children.
The closure of the field is applied only at realised arguments, which is what the model records.

## Realisation beyond plain families, step 5: tables over data (2026-12-23)

Standard axioms only (propext, Classical.choice, Quot.sound). No typing, declaration, reduction,
erasure, evaluation or model definition changed.

Proved.

- Full/RealUnique, Full/RealSpineUnique: a term has at most one runtime value at an observation type
  (`Real.unique`), and convertible arguments have the same values (`Values.unique`).
- Full/RealTableReads: the runtime table and the kernel table read the same entry
  (`Unindexed.tableReads`, `Early.tableReads`).
- Full/TablePure: `Pure.unindexed_realisation` and `Pure.pure_unindexed` for programs whose families
  have no indices, `Pure.early_realisation` and `Pure.pure_early` for programs where every table
  precedes every indexed family. Tables range over any first order data. No other premise.
- Full/TableExamples: booleans, a table on them, then the length indexed lists. The erased call runs
  to `1` and `call` gives the kernel reduction. `not_literal`, `not_unindexed` and `not_plain` show
  that no earlier theorem covers it.

Classes covered by the closed theorem: tables on literals or no tables (`Pure.pure`), no indices
(`Pure.pure_unindexed`), early order (`Pure.pure_early`). Not covered: a table over data declared
after an indexed family. It needs `ReflectsIndices`, item 3 of the list above.

# The source calculus with stages and run facts

Files in `LambdaP/Stages/`, on the terms and tables of `Full/`. Standard axioms only. No rule or
definition of `Full/` is changed. Order of work: A definitions, B `lem:witness` and `lem:typing`,
C auxiliary globals, `eq:square`, `lem:simulation`, `thm:adequacy`, D `thm:conservativity`,
`cor:iff`, `prop:tight`, `prop:cycle`.

## A. Definitions (done, 2026-12-23)

- Stages/Closing: `Closing` sends constants and run facts to closed terms, `Tm.close` applies it.
  It commutes with renaming, substitution and the operations of a signature. Every translation of
  the paper (by witnesses, by unrolling, by auxiliary globals, elimination of definitions) is one.
- Stages/Fixed: `Family.Fixed`, `Primitive.Fixed`, declarations which a closing leaves alone, and the
  computed types and reducts of such declarations (`methodTele_close`, `elimReduct_close`).
- Stages/Source: `Stage`, `Stages` (a list, newest first), `Base`, `load`, `opaques`, `machine`,
  `HasFact`, `Judge`, `WellFormed`, `Conservative`. The evaluator and the scope of facts are
  parameters (`Calculus`), and `strict` is the calculus of the paper.
- Stages/Names: `Judge.named` (a typed term mentions only declared names), `Judge.scoped`,
  `Tm.close_congr`, `eraseWith_congr`, `Judg.source` (every pure judgement is a source judgement).
- Stages/Translation: `Translates` (the condition at each kind of declaration) and
  `Translates.judg` (then the closing preserves every judgement of the source calculus).
- Stages/Example: `Example.stages_formed`, a well-formed signature with two partial blocks and two
  run facts. The type of the second partial constant mentions the first, and the second run uses the
  proof given by the first run fact.

### Rules and side conditions of the paper

| Paper, sec:calculus | Lean clause |
| --- | --- |
| signature (D, total, partial, run facts) | `Base` (D, primitives, initial definitions) and `Stages` |
| rules of the pure calculus | constructors of `Judge`, the same text as `Judg` over `(load B r).sig` |
| T-Partial: (p : A_p, w_p, F_p) in the signature gives p : A_p | `Judge.partialConst`, premise `opaques r p = some d` |
| T-ByRun: (b_i, N_i) is a run fact | `Judge.byRun`, premise `K.scope r i earlier b budget`, for `strict` this is `HasFact` |
| T-ByRun: i < j, the stage of the declaration being checked | `HasFact` in the prefix `r` of that declaration (`HasFact.lt`) |
| T-ByRun: b_i is a boolean in the prefix of i, empty context | premise `Judge earlier [] (.typed b boolType)` |
| T-ByRun: FV(b_i) is empty | premise `b.Scoped 0` (follows from the previous one, `Judge.scoped`) |
| T-ByRun: eval within N_i of the erasure in E of the prefix returns (True, s_i) | premises `sourceCode B earlier b = some e`, `K.run (machine B earlier) e steps unfoldings trueValue`, `steps ≤ budget` |
| no unfolding of partial constants, no reduction of byRun to reflexivity | no constructor of `Judge` concludes an equality at `.const p` for partial p or at `.byRun i` |
| stages: base, total, structural block, partial block, one run fact | `WellFormed.base`, `.total`, `.block`, `.partials`, `.fact` |
| all dependencies of a stage lie in its prefix | every check of a stage is a `Judge` over its prefix |
| A_p a type and w_p : A_p in the prefix | `WellFormed.partials`, premise `Checked K B r d.type d.witness` |
| F_p : A_p in the prefix with opaque placeholders for the block | `WellFormed.partials`, premise `Judge K B (.partials M :: r) [] (.typed d.body d.type)` |
| a run in a body does not depend on its block | `HasFact` gives only stages below the block |
| every body, witness and run boolean is erasable | `Runnable` in `.total` and `.partials`, `Erasable` in `.block` and `.fact` |
| a recorded run for every fact | `WellFormed.fact`, premise `Succeeds` |
| E maps partial p to the erasure of F_p, a total global to its runtime body | `machine`, `partialCode`, `Program.addTotal`, `Program.addBlock` |
| erasure of p is p, of byRun is () | `eraseWith` with `runtimeName`, `.byRun` clause of `eraseWith` |
| conservative over the base | `Conservative` |

Representation choices. A run proof is named by the number of its stage (`Tm.byRun i`) and not by its
boolean, so two facts with one boolean have two proofs. The placeholders of a block are constants
without an unfolding rule, not context variables. The booleans are family 0 of the base. Erasure is
a partial function on raw syntax, so a stage also records that the code exists, as `Pure` does.
Higher-order primitives with their own cost were added later; see the section with that name. A source case
without recursion is `Tm.split` since 2026-12-23, see "Source cases".

## B. Witnesses and unrolling (done, 2026-12-23)

- Stages/Definitions: `DefinesOver S T` (T is S with finitely many checked definitions),
  `DefinesOver.eliminate` (the definitions are replaced by closed terms of S, every judgement is
  preserved and the names of S are kept) and `DefinesOver.conservative`. This is the first assertion
  of `lem:substitution` on elimination of definitions, which was missing. `Family.Checked.fixed` and
  `Primitive.Typed.fixed`: a closing which keeps the names of a prefix keeps its declarations.
- Stages/Blocks: lookups in a structural block (`Program.addBlock_new`, `addBlock_old`), a checked
  block is a sequence of definitions (`Program.addBlock_defines`), translation commutes with the
  recursor term of a block (`Block.kernel_close`).
- Stages/Unrolling: `unroll` (U^j, simultaneous in the block, prefix fixed), `unrolling depth r` (the
  interpretation, one depth for each stage), `target B depth r`, `unroll_typed` (**lem:typing**, each
  U^j has the translated type), `WellFormed.unrolled` (the interpretation is a translation, given
  `Justified`: at each run fact the translated boolean is convertible to `True` in the translated
  prefix).
- Stages/Witness: `typing_any_depth` (**lem:typing** for signatures without run facts, any depths),
  `witness_translation` (**lem:witness**, depth zero, typing and conversion), `witness_consistent`
  (its last sentence), `unroll_succ` (the two-step defining equation of the paper),
  `Unrolled.conservative`.

Difference in the proof. The last sentence of lem:witness needs thm:pure only at the pure base,
not at the translated signature, because the definitions of the target are eliminated.

## C. Auxiliary globals and simulation (2026-12-23)

- Stages/ErasureMap: `erase_identity` (**`|t†| = |t|†`** for a translation which renames constants),
  `runtimeWith_close` (the same for the clauses of a structural block), `Erasable.close`,
  `Pure.bodies_mapNames`.
- Stages/Presentation: `present B aux k r` (the paper's Σ'_k: `p_0, ..., p_k` declared by depth across
  the block), `dagger` (t†), `Extension` (pure extensions of the base), `WellFormed.presented`: the
  presentation is a pure extension, t ↦ t† preserves typing and conversion, and its runtime bodies
  satisfy **eq:square** (`Presented.total`, `Presented.witness`, `Presented.body`). The premise is
  `Settled`: at each run fact b_i† is convertible to `True` in the presentation of its prefix.
  `WellFormed.auxiliary`: auxiliary names exist for every well-formed signature.
- Stages/Expansion: `Expanding.entry` (expanding p_j gives U^j(p)), `Presented.expands` (the expansion
  is a translation of Σ'_k into the target of the interpretation), `WellFormed.justified`.
- Stages/Simulate: `Eval.mapNames` (evaluation does not depend on names), `Presented.square`,
  `Presented.simulation` (**lem:simulation**, with `ValRel k (k - u)`, equal steps, and a run which has
  no auxiliary global of depth zero), `Presented.simulation_ground`. The induction is the one of
  `Simulation.lean`, reused.
- Stages/Observations: observation types and decodings pass from the base to every pure extension
  (`Observation.extend`, `Decoding.define`), the booleans are an observation type with a decoding in
  every signature with the kernel claims.

## D. Conservativity (2026-12-23)

- Stages/Discriminate: `refute_typed`, a closed function from `Id Bool False True` to the empty type.
- Stages/Conservativity: `BoolAdequate` and `Simulates` for any evaluator, `WellFormed.settled` (the
  induction on stages, a fact uses the presentation of its prefix), `WellFormed.interpretation`,
  `WellFormed.conservative` ((i) to (ii) of cor:iff), `Base.Formed.pureTheorem` (thm:pure at every
  pure extension of a formed base), `Base.Formed.boolAdequate`, `conservativity`
  (**thm:conservativity**), `conservative` and `consistent` (its last two claims). None has a
  hypothesis on the base besides that it is formed.
- Stages/Adequacy: `adequacy_without_facts` (**thm:adequacy**, the statement of the paper), `adequacy`
  (its extension to signatures with run facts, for depths which cover their recorded runs),
  `adequacy_both` (the same conversion in the presentation Σ'_k), `adequacy_refutes` (the last
  sentence: no closed proof of `Id A t a` when the base refutes `Id A (quote v) a`).
- Stages/Equivalence: `conservativity_iff` (**cor:iff**, the three statements at a fixed base, for any
  evaluator with `Simulates`, at every formed base),
  `Extension.staged` (a pure extension is a well-formed signature without partial constants),
  `Extension.inconsistent` (a wrong boolean run gives one inconsistent run fact), `yesRun` (an
  evaluator which simulates and is not adequate, so the negative side is not vacuous). The assumption
  that the unfoldings are at most the cost is not used, only that their number is finite.
- Stages/Tight: `depth_is_tight` (**prop:tight**: for every u ≥ 1 one run fact, every successful run
  has u unfoldings, the interpretation at depth u - 1 makes the boolean equal to `False`, and the run
  proof is not typed there), `walk_value` (the unrolling at depth j is `True` at n exactly when
  j ≥ n + 1), `check_runs` (the run takes 3 n + 3 steps and n + 1 unfoldings). The body is the source
  case of the paper: c Zero = True, c (Succ n) = c n.
- Stages/Counts: the remark after prop:tight on a vector of counts. `counts_are_tight`: for every list
  of numbers there is a signature with one run fact for each position, whose successful runs have the
  number of unfoldings at that position, and the interpretation at depth k justifies its facts exactly
  when k is at least every number. `no_smaller_depth`: a depth computed from the counts alone is at least
  every count. `HasCounts.justified`: the largest count is enough for every signature with these counts.
  The tests are calls of one constant at different numbers.
- Stages/Cyclic: `cyclic_inconsistent` (**prop:cycle**, typed: the block and the later run fact are
  well-formed in the relaxed calculus, the run of `π₁ p` takes 11 steps and one unfolding, and a
  closed term has the empty type), `not_stratified` (the same signature is not well-formed in the
  calculus of the paper), `kept_diverges` and `kept_rejected` (the other orientation has no run).
  The relaxed rule is `cyclicScope`: only the scope of T-ByRun changes. `only_the_body`: every check of
  the example but the one of the body holds in the calculus of the paper. `kept_not_formed`: the block
  with the other orientation is not well-formed in the relaxed calculus.
- Stages/Remarks: `base_exact` (with no stage the source judgement is the pure judgement),
  `budgets_suffice` (the theorem at depth max N_i), `any_interpretation` (every typed interpretation
  which keeps the base gives conservativity), `unroll_succ_holds` (the equation of the unrolling at every
  well-formed prefix), `no_void_partial`.
- Open/IndexedTable: `onEmpty`, a table on the lists of length zero, checked after the lists
  (`onEmpty_checked`), and `listThenTable_kernel`. No order puts this table before the family.
- Stages/ExampleTable: a base with a table on the booleans, the lists with an index and then a table which
  reads the lists; mutual partial constants which loop on some inputs and disagree with their witnesses; a
  definition with an erased and a retained proof; two facts, the second through a definition of the first.
  `own_formed`, `own_conservative`, `own_consistent`, `depth_three` (conservativity at the depth of its
  runs), `depth_zero` (the witnesses do not justify the facts), `pong_true` (adequacy). Refused:
  `small_budget`, `witness_not_run`, `self_run`.
- Stages/Remarks: `Judge.lift`, `Judge.later` (a judgement holds after every later stage).
- Stages/LazyNat: the signatures `omega N` of thm:omega, with the thunked numbers, the total test, the
  partial constant and the facts below N. `test_zero`, `test_lz`, `test_ls` (the equations of the test
  are conversions of the pure target), `check_runs` (the check at n takes 11 (n + 1) steps and n + 2
  partial unfoldings), `omega_formed` (every finite part is well-formed), `has` (the fact at n).
- Stages/Omega: **thm:omega** on the typed calculus. `Union` is the directed union of the finite parts.
  `union_has`, `union_conservative`, `union_consistent`, `no_standard` (no interpretation in the standard
  sets, with the initial algebra as an inductive type of Lean, validates the union on the fragment
  `Term`). The union asks that one finite part has the whole derivation: see the points for the paper.
- Stages/OmegaModel: `finite_standard`, every finite part has an interpretation in the standard sets, so
  the notion refuted by `no_standard` can be met. `Term.value` (a translated term at closed values is
  convertible to the closed term of its value) and `quote_inj` (convertible closed values are equal).
- Stages/Uniform: the refutation after thm:omega. `rank_typed`, `rank_ls` (the rank by the recursor),
  `failure_typed` (every thunked number fails the test at the successor of its rank, by induction),
  `bounded_typed` (the closed function which refutes the uniform statement at every thunked number, in
  every pure signature with the four families and the test), `common_refutes` (the signature with the
  opaque constant and no run fact proves the negation of `forall n, P n`), `union_refutes`,
  `union_not_uniform` (the uniform statement has no proof over the union) and `instances_not_uniform`
  (every numeral instance, the negation, and no proof of the closure). `uniform_at`: the instance at a
  numeral is the statement of the run fact.
- A method of a structural block, and of a source case, must be written as abstractions: the clause is
  read under them. `Method.short_refused` and `Method.long_formed` show that a method given as a variable
  is refused and that its expansion is accepted, so no function is lost.
- Stages/ExampleSound: the example with nested run facts meets every hypothesis of `conservativity` at
  depth two (`depth_two`), is conservative and consistent, and `depth_zero` shows that the
  interpretation with witnesses does not justify its facts.

### What remains

Nothing in the source calculus of the paper. Higher-order primitives and the refutation after thm:omega are
done. thm:interp, thm:converse and thm:unroll, about the theory of Lean, are outside this package.

### Points for the paper

No statement was found false and no premise was added to a rule.

- thm:omega, "Any particular derivation mentions only finitely many facts": the rule for a default branch
  on literals has one premise for each remaining literal, so a derivation can be infinite and can use a
  different fact in each premise. The mechanised union asks that a finite part has the derivation. The
  paper should define the union so, or say why such a derivation can be made finite.
- The run of the test at m has m + 2 partial unfoldings, as the paper says. Its cost here is 11 (m + 1)
  steps for the terms of `LazyNat`; the 7 (m + 1) of the paper is for the Ambiguos program.
- The remark after prop:tight asks for independent tests. One constant at different arguments is enough.
- The section on the mechanisation describes an older state: lem:witness, lem:typing, thm:pure in full,
  thm:adequacy, thm:conservativity, cor:iff, prop:tight, prop:cycle and thm:omega on the typed calculus are
  now mechanised.
- thm:adequacy uses one decoding in the base, in Σ'_k and in the interpretation. Two facts are used
  without being said: a decoding of the base is a decoding of every pure extension
  (`Decoding.define`), and the decoded value is a term of the base (`quote_in_base`). Both hold.
- The last sentence of lem:witness and the consistency in thm:conservativity need the kernel claims
  of thm:pure at the base only, because the definitions of the target are eliminated.
- cor:iff does not use that the partial unfoldings are at most the cost, only that their number is
  finite. It holds at each fixed base, with adequacy over the pure extensions of that base.
- The interpretation of a later stage at depth k needs lem:typing at every depth j ≤ k, not only at
  k, to expand the auxiliary globals (`unrollAt_typed`). The lemma of the paper gives this.

# Tables over data after an indexed family

What is needed is `ReflectsIndices U S` (Full/TreeOrder) at the prefix `U` of each table: a closed
equality of the final signature `S` between index tuples typed in `U` is an equality of `U`.

## The argument

1. Raw confluence. Every typed equality of `S` is a raw conversion: the two sides have a common
   reduct under untyped parallel reduction. A term typed in `U` mentions only names of `U`, and so do
   its reducts, so the conversion is a conversion of `U`. **Proved** (`Judg.reflectRaw`).
2. Interpretation with blocked terms. Types are interpreted at a signature and a context, with a case
   for terms whose weak head reduction stops at a term which is not a value (a variable, or a table
   call which waits). It makes no claim on canonical forms, so it does not use that the tables are
   total, and it exists for every ordered signature, in any order of tables and families. **Proved**
   (`Ordered.openInterprets`, `Judg.openTerm`, `Judg.openEqual`).
3. Contexts. The first idea was to replace a context by names with empty tables, interpret the closed
   terms, and abstract the names again. The interpretation at a context makes both steps unnecessary:
   a variable is a blocked term, so the identity substitution is related to itself.
4. Injectivity in open contexts. A semantic type records the head of the type with the classes of its
   parts, so convertible products have convertible parts, and the same holds for identity types and
   members of families. **Proved** where a contraction needs it (`TypePath.products`,
   `Related.proof`, `Judg.iotaStep`).
5. Subject reduction. Raw parallel reduction from a term typed in `U` is a typed equality of `U`, by
   induction on typing. Congruences use the congruence rules. Each contraction uses 4, and the
   contraction of an eliminator uses that the interpretation types the reduct. **Proved**
   (`Judg.stable`, `Judg.subject`).
6. By 1 and 5, two terms of one type in `U` which `S` proves equal are equal in `U`, in any context
   (`Judg.reflectTerms`). For index tuples this is `ReflectsIndices U S`. **Proved**
   (`Ordered.reflects`).
7. The statements without a class of bases: thm:pure, adequacy, conservativity, consistency and
   cor:iff for every pure base. **Proved** (`Pure.pureTheorem` and `Stages/`).

## A1. Raw conversion (done, 2026-12-23)

Files in `LambdaP/Raw/`. Standard axioms only. No definition of `Full/` changed.

- Raw/Parallel: `Par`, parallel reduction of raw terms, stable under renaming and substitution. Two
  tables of a literal case are compared by lookup, as in the congruence rule of the calculus.
- Raw/Confluence: every term has a complete development (`Tm.develops`), `Pars.confluent`, `Conv`
  (having a common reduct) is an equivalence.
- Raw/Conversion: `Judg.converts`, every typed equality is a raw conversion.
- Raw/Prefix: `Judg.declared` (a typed term mentions only declared names), `Par.restrict`,
  `Conv.restrict` and `Judg.reflectRaw`: **later declarations prove no new raw conversion between
  typed terms of a prefix**. This is the untyped half of the reflection.

## A2. An interpretation with blocked terms (done, 2026-12-23)

Files in `LambdaP/Open/`. Standard axioms only. No definition of `Full/` or `Stages/` changed. The
files follow the closed model of `Full/` one by one, without realisers, and with a case for blocked
terms.

- Open/Model: `Place`, a signature with a context, `Interp`, `Meaning`. A semantic type records the head of the type with the classes of
  its parts up to typed equality.
- Open/Tables: a table call at related arguments computes on both sides or on neither.
- Open/Fundamental: `Ordered.openInterprets`, **an ordered signature interprets all its judgements
  over every formed context**, with no hypothesis on the order of tables and families. `Judg.openTerm`
  and `Judg.openEqual`: a typed term is related to itself over its own context, and typed equal terms
  are related.

## A3. Subject reduction and the reflection (done, 2026-12-23)

- Open/Heads: `TypePath.same`, `TypePath.products`, and each contraction as a typed equality at any
  type of the redex, in any formed context: `Judg.betaStep`, `zetaStep`, `jStep`, `branchStep`,
  `defaultStep`, `tableStep`, `unfoldStep`, `iotaStep`. The last one allows another spelling of the
  parameters in the constructor.
- Open/SubjectReduction: `Judg.stable` (one parallel step), `Judg.subject` (**subject reduction** for
  open terms), `Conv.typed` (typed terms with a common raw reduct are equal), `Judg.reflectTerms`
  (**later declarations prove no new equality between terms of a prefix**), `Judg.reflectFields` (the
  same for tuples), `Ordered.reflects`.
- Open/PureTheorem: `Ordered.model`, `Ordered.kernel`, `Ordered.tableReads`, `Pure.realised`,
  `Pure.pureTheorem` (**thm:pure** with no hypothesis besides `Pure P`).
- Stages: `Covered` and `covered_iff` are removed. `conservativity`, `conservative`, `consistent`,
  `adequacy`, `adequacy_without_facts`, `adequacy_refutes` and `conservativity_iff` lost their
  hypotheses on the pure target.

For the paper: thm:pure is stated for every base and holds for every base. Its proof in the appendix
should say how a table reads its arguments when an indexed family comes first: the index equalities
of the whole signature reflect into the prefix of the table.

# Source cases (finding F1 of the audit)

The paper lowers a source case without recursive calls to a runtime case, not to the recursor, so it
computes no recursive result. In the kernel there is only the recursor. The Lean form is `Tm.split`,
with the arguments of the recursor and three new rules. No old rule changes.

- `split`: a source case has the typing premises and the type of the recursor.
- `splitCong`: its congruence, with the premises of `elimCong`.
- `splitElim`: a source case is equal to the recursor with the same arguments. So conversion sees only
  the recursor, and one weak head step (`Red.split`) turns the case into it.

The runtime code of a source case is a case on the scrutinee. The branch for a constructor binds its
retained fields only. A recursive result has no runtime code, so a method which needs one in a
retained position has no erasure, and such a term must be written with the recursor.

1. The form, its rules and all kernel theorems (`Full/`, `Raw/`, `Open/`, `Stages/`). **Done**.
2. The erasure and its realisation. **Done**, so thm:pure, simulation, adequacy, conservativity and
   cor:iff hold with source cases, with the same statements.
   - Full/Erasure: the modes `clauses` (one branch for each constructor of the member) and `clause` (the
     binders of one method). A retained field reads its position in the tuple, a hypothesis has no code.
   - Full/RealClauses: `RealClause` (what a clause realises) and its proof for each former.
   - Full/RealInduction: `Judg.erased` proves the code and the clauses of a term together.
   - Full/RealSplit: `ModelWorld.splits`. The typing of the selected method at the fields and at the
     recursion hypotheses is the chain of the recursor, taken at names with no code.
3. prop:tight with the body of the paper and its count of n + 1 unfoldings. **Done**
   (`Stages/Tight.lean`).
4. The program of the audit, `Stages/SourceCase.lean`. The block `q Zero = q Zero`, `q (Succ m) = True`:
   `case_accepted` (with a source case the fact at every successor is accepted, in 3 steps and one
   unfolding), `rec_refused` (with the recursor no fact is accepted), `bodies_equal` (the kernel proves
   the two bodies equal). **Done**.

# Higher-order primitives

The paper gives three things. An operation is applied to all its arguments, `op(e)`, and its runtime rule
evaluates the arguments, binds them in a fixed body and charges one step, whatever the number of arguments.
The body mentions no partial constant. In the kernel the operation abbreviates a fixed term over earlier
pure declarations, and the runtime body is the erasure of that term. Operations belong to the pure base.

## The design

- An operation is a definition of the signature together with a calling convention. The signature has a new
  table `operations`, which gives the marks of the arguments of the definitions that may be called. An entry
  can be declared for an earlier definition whose body starts with a binder for each argument, with the same
  marks. So the operation with arguments `x : A`, result `B` and term `t` is the definition
  `λ x : A. t` of type `Π x : A. B`, declared as an operation.
- The term `Tm.call g marks a` is the operation applied to a full tuple. Three rules are added and no old rule
  is changed. `call`: it has every type of the application of `g` to the members of `a`. `callCong`: equal
  applications give equal calls. `callApps`: a call is equal to the application. One weak head step turns the
  call into the application.
- The erasure of a call is `hprim g` on the retained arguments. The runtime table `higher` at `g` is the body
  of the code of `g` under the binders of its retained arguments.
- The erased language already has `hprim`. Its rule bound the whole tuple as one value, which no expression can
  take apart. It now binds the members, as in the paper.
- A stage adds no operation, so operations are those of the base and their bodies mention no partial constant.

## Why it is faithful

- The paper says that an operation abbreviates a term, and treats it with the defined names in the pure proof.
  An abbreviation is a transparent definition, so its typing and conversion are those of the application.
- The rules of the paper, on the arguments and on the term `t`, are to be proved as derived rules: the call has
  type `B[a/x]` when `a` fits `A`, equal arguments give equal calls, and the call is equal to `t[a/x]`.
- The call is not elaborated away. The code of the source keeps `hprim`, with the cost of the paper, in the
  source signature, in the presentation and in the pure target. So the simulation keeps its exact step counts.
- The definition is also a constant and can be used as a curried function, at the cost of a global and one step
  for each argument. A signature of the paper which does not use it has the same judgements and runs.
- An alternative was to let every total definition be called, with no table. Then the pure extensions would have
  operations which the base does not have, and cor:iff would be about a larger calculus than that of the paper.

## The argument

1. Kernel. The interpretations, confluence and subject reduction see the call as a term with one step to the
   application, as they see a source case. No new model is needed.
2. Realisation. A run of the call gives a run of the application with the same value: the arguments have the same
   runs, and after the global and one application for each argument the same body runs in the same environment.
   The application is typed by the premise of the rule, so its realiser is the realiser of the call.
3. Simulation. The bodies of the operations mention no partial name, so they are related to themselves. The
   presentation has the same operations with the same bodies.
4. Translation. Every translation keeps the constants of the base, so it sends a call to a call of the same
   operation.

## Order of work

1. The rule of evaluation, and the three rules in the kernel (`Full/`, `Raw/`, `Open/`, `Stages/`).
   **Done**. In the kernel: `Judg.call`, `Judg.callCong`, `Judg.callApps`, the step `Red.call`, and
   `Par.callApps` for confluence. The declaration is `Ordered.higher`, and `Pure.higher` with its code.
2. The erasure and its realisation, so thm:pure. **Done**: `RealTerm.call` in `Full/RealCalls.lean`, by
   the fact that a run of the call gives a run of the application with the same value.
3. The runtime of a signature, the simulation, adequacy, conservativity and cor:iff. **Done**. The body of an
   operation is `Program.entry`. `Base.Formed.clean`: it mentions no partial constant. `Extension.entry`: a
   pure extension of the base has the same operations with the same bodies. No statement of a main theorem
   changed. `Translates` has one more field: a translation keeps the operations and their names.
4. The derived rules of the paper. **Done**. `Full/Calls.lean` states an operation as the paper does, with a
   telescope of arguments, a result type and a term (`Abbreviation`), and declares it
   (`Abbreviation.Checked.ordered`, `Abbreviation.Checked.pure`). `Signature.Offers.typed`, `.equal` and
   `.unfolds` are the rules on the arguments and on the term. `Program.entry_abbreviate`: the runtime body is
   the erasure of the term. `higher_eval`: the rule of evaluation with the cost `1 + s + s_1 + ... + s_n`.
   `Stages/Calls.lean` proves the same rules for source arguments (`Offered.typed`, `Offered.equal`,
   `Offered.unfolds`). They need substitution in the source calculus, `Judge.subst` in
   `Stages/Substitute.lean`, which was not proved before.
5. An example with a callback which unfolds a partial constant. **Done** (`Stages/ExampleCall.lean`): an
   operation with two retained arguments and an omitted proof. `called_runs`: 7 steps and 2 unfoldings, both
   in the callbacks. `applied_runs`: the application of the definition takes 9 steps, one more for each
   retained argument. `stages_conservative`, and `depth_zero`: the witnesses do not justify the fact.

## Definitions which changed

- `Eval.hprim`, `Shared.hprim` and `Counted.hprim` bind the members of the argument tuple
  (`Val.bindAll`) and not the tuple.
- `Signature` has the table `operations`, `Tm` the form `call`, `Judg` and `Judge` three rules each, `Red` one
  step, `Ordered`, `Pure` and `Early` one declaration.
- `Program.Runs` has the field `higher`: the runtime has the body of each operation. It says nothing about a
  program with no operation. `Program.machine` and `Stages.machine` meet it, where they had `trap`.
- `Translates`, `Unfolds`, `RealWorld`, `Total`, `Plain`, `Grows` and `Extends` have one more field, about the
  operations. They are auxiliary. Only `any_interpretation` has one of them, `Translates`, as a hypothesis, and
  there the new field follows from the other hypotheses (`operations_kept`).

## Points for the paper

- The sentence in the conclusion which says that the development has no higher-order primitives and no
  refutation of the uniform statement is no longer true.
- The section on pure declarations gives the term of an operation but not its rules. It should say that an
  operation has a telescope, a result type and a term `t` over the telescope, that `op(e)` has the type
  `B[e/x]`, that it is equal to `t[e/x]`, and that operations belong to the base.
- The rule of evaluation speaks of all arguments. After erasure these are the retained ones. An omitted argument
  is not evaluated and has no variable in the body.

# Counting references (prop:hits)

Before 2026-12-25 only the untyped runs of `SharedHits.lean` were checked, and the three references were
counted by hand. Standard axioms only. No rule and no definition of the calculus changed.

- `References.lean`: `Referenced`, the rules of `Shared` with a second number, which adds one at every
  reference to a partial constant, whether its value is computed or found in the table. The first number is
  the count of unfoldings of `Shared`. `shared_iff_referenced`: the runs are those of `Shared`, with the same
  table, unfoldings and value. `Referenced.deterministic`: a run has one such number. `MakesReferences` is
  the statement for a closed expression from the empty table.
- `Stages/References.lean`: the chain of `d` constants, `d - 1` aliases and the test, over the base of
  `Stages/Tight.lean`. `check_refers` (`d + n` references, `d` of them unfoldings), `check_runs`
  (`d (n + 1)` unfoldings without sharing), `link_value` and `links_depth` (the translation is true exactly
  from depth `d (n + 1)` on). `counting_references` is the proposition, on the block written out, which is
  the chain of two. `alias_counts` and `no_multiple_bounds` are the remark after it.
- False at a depth means `FalseAt`: the target at that depth proves the negation of the translated equation.
  It is proved from the stronger fact that the translated boolean is convertible to `False`, and with
  consistency it follows that no term proves the translated equation. All three are fields.
- `Stages/Tight.lean`: `numeral_code`, `case_source` and `body_value` now hold in every signature over the
  base, so both files use them.

The test of sec:lazy was also checked on untyped code only (`Examples.lean`), and the typed test of
`Stages/LazyNat.lean` is a definition with the recursor, with another cost. `Stages/LazyBlock.lean` has the
test as a structural block, as the paper writes it. Its kernel term is the one of `LazyNat`, so the typing and
the equations are reused. `lazy_test` holds for every number, and `lazy_three` is the case of 28 steps and
five unfoldings. The paper gives the step counts for its implementation, and they agree with the evaluator of
the calculus.

Open, and only a remark in `Stages/Omega.lean`: every set interpretation restricts to the fragment of
`no_standard`. The development has no definition of a set interpretation of the whole calculus. It would have
to give sets to every context, type and term, the universes and all families included, and a definition made
up for this one theorem would hide what it leaves out. The header of the file lists the four steps. The part
which needs no such definition is proved: `Term.typed`, the terms of the fragment are typed.

# Lean's own theory

A feasibility study (2026-12-23) of thm:interp, thm:converse and thm:unroll. Nothing in this package proves
them, and no dependency was added. The judgement of Lean4Lean leaves the constants and equations of the
environment free, so thm:interp can be stated over it without a definition of inductive declarations,
which Lean4Lean does not have on its main branch. A trial outside this package proves thm:interp and
conservativity over that judgement with standard axioms only. thm:unroll and thm:converse look feasible and
were not tried. Adequacy of Lean's compiler and the agreement of the kernel with the declarative theory
would stay outside. A separate package which requires Lean4Lean is the smallest way to include them.
