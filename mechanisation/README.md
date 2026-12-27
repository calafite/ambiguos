# Mechanisation of λP and certificates for Lean

Lean 4.37.1, core and `Std` only, no Mathlib. Companion to
`paper/metatheory.tex`.

```sh
lake build
```

`lake build` builds two development libraries and an audit. `LambdaP` holds the results: no `sorry`, no
added axiom, no `native_decide`, and at most `propext`, `Classical.choice` and
`Quot.sound`. `CertifyTests` holds the inputs of the certificate command: it
calls `native_decide` on purpose, substitutes dishonest runtime code and states
a false axiom. Never import it. `LambdaPAudit` checks the axioms of every declaration
in the `LambdaP` modules.

## What is proved

| Result | Theorem | File |
| :--- | :--- | :--- |
| Simulation with step counts, no depth-zero global reached | `simulation`, `simulation_ground` | `Simulation.lean` |
| Fundamental theorem: every derivable expression is realised by its denotation | `Derives.sound` | `Derivation.lean` |
| Run facts of derivable programs hold at every depth at least the unfolding count | `run_fact_derived` | `Derivation.lean` |
| A partial function carried through the whole argument | `Countdown.test_holds` | `Countdown.lean` |
| Confluence of the pure target's reduction | `Red.confluent`, `Conv.trans` | `Pure/Reduction.lean` |
| Consistency, canonicity and adequacy of erasure for a core of the pure target | `consistent`, `canonicity_bool`, `adequacy_bool`, `adequacy_nat` | `Pure/Theorems.lean` |
| A sharing run has an unshared run with the same value | `Shared.unshare`, `run_fact_shared` | `Sharing.lean`, `Realisability.lean` |
| A sharing run which stores counts with its values computes the unshared unfolding count exactly | `Counted.replay` | `Replay.lean` |
| The count of a sharing run is not a depth bound | `shared_count_unsound` | `Examples.lean` |
| A sharing run has one number of references to partial constants, hits included, and the count agrees with the sharing evaluator | `shared_iff_referenced`, `Referenced.deterministic` | `References.lean` |
| That number is not a depth bound either, on untyped code (typed below) | `SharedHits.too_shallow` | `SharedHits.lean` |
| Thunked natural number, on untyped code (typed below): 28 steps and 5 unfoldings at three; depth one false, depth three true | `lazy_counts`, `lazy_shallow`, `lazy_three` | `Examples.lean` |
| Tightness of the depth bound, for every count | `depth_tight` | `Examples.lean` |
| The successful run behind the cyclic run fact, and no run for the other orientation | `dropped_runs`, `kept_diverges` | `Cycle.lean` |
| An analogue over a Lean datatype of the thunked-natural theorem | `finite_facts`, `not_uniform` | `Thunked.lean` |

Realisation is a partial-correctness predicate: it speaks of successful runs
only, so an expression with no run realises every element of every type.
`run_fact_derived` is not vacuous for this reason, because it assumes a
successful source run and the simulation produces a target run.

## Certificates

`Certify.lean` defines `#certify`, which rebuilds Lean theorems resting on
`native_decide` facts about `partial` definitions. It is a program, not a
theorem: what it produces is checked by the kernel, and nothing is claimed
about when it succeeds. `CertifyTests/Examples.lean` lists what it accepts and
what it must refuse, and `CertifyTests/Stress.lean` holds the larger cases.
`evaluation/README.md` reports what it did on 61 facts of public packages.

It refuses inductive families which mention a partial constant and any axiom
besides the three standard ones. It fails on facts whose evaluation needs a
step the kernel cannot take, as in the examples with the opaque `mixHash`.

## The calculus in the paper's own terms

`Full/` states the pure target as the paper does: typed judgemental equality,
arbitrary mutual indexed families, marks, primitives, literals and definitions.
Checked so far: renaming, substitution and functionality of the judgements,
deterministic weak head reduction, a closed-term model, closure of the model
under typed reduction, and uniqueness of the interpretation. The fundamental
lemma `Ordered.interprets` holds for every ordered signature given the tree
condition on atomic tables (`Primitive.Reads`). The condition is proved for
signatures without families and for plain families (`Full/PlainFamilies.lean`,
no parameters or indices, fields literals, earlier plain members or binder free
recursion), so there `Ordered.plainModel` is unconditional and gives
consistency, disjoint constructors and canonicity at data types
(`Full/PureKernel.lean`). Closed realisation of erasure and `Pure.plain_pure` are proved for plain
programs, and for every program, whatever its families (parameters, indices, dependent field
types, omitted fields, recursive fields with or without binders), with tables on literals or no
tables (`Pure.literal_realisation`, `Pure.pure`, `Full/LiteralPure.lean`; the thunked naturals and
a W type are run in `Full/LazyExamples.lean` and `Full/WExamples.lean`). The tree condition is also proved for unindexed families with any
parameters (`Ordered.unindexedModel`, `Full/TreeTables.lean`), for tables with
literal arguments only and for signatures without tables, with indexed families
allowed (`Ordered.literalTablesModel`, `Full/Staged.lean`). In general it needs
`ReflectsIndices`: the whole signature proves no new equality between index terms
of the prefix of a table. `Ordered.reflects` proves it for every ordered prefix
(`Raw/` and `Open/`: confluence of raw reduction, an interpretation with blocked
terms over every context, and subject reduction). So the fundamental lemma, the
realisation of erasure and the whole theorem hold for every pure program, in any
order of families, tables and definitions: `Ordered.model`, `Pure.realised` and
`Pure.pureTheorem` in `Open/PureTheorem.lean`.
`Full/Statement.lean` states the theorem of the paper on the pure target in
full (`PureTheorem`: the kernel claims and `Adequate`, with `Observation`,
`Decoding` at constructor trees and `Realisation`). `Full/Readback.lean` proves
for every signature with a model that a runtime value realising a term at an
observation type is the retained tree of a typed constructor tree convertible
to the term (families with parameters, indices and omitted fields included), so
`Full/Adequacy.lean` gives adequacy for every decoding from `Realisation` alone
(`Ordered.adequate_of_model`). `Realisation` itself is proved for plain programs
(`Pure.plain_pure`, `Pure.realisation`) and for every program with tables on literals or no tables
(`Pure.literal_realisation`), with tables over data when no family has indices
(`Pure.pure_unindexed`) or every table precedes every indexed family (`Pure.pure_early`,
`Full/TablePure.lean`, run in `Full/TableExamples.lean`), and for every pure program in
`Open/PureTheorem.lean`. `Full/Quote.lean` constructs the decoding of plain
signatures and `Full/BoolAdequacy.lean` instantiates it at the booleans.
`Full/Shapes.lean` separates products, families and literals in the model.
`Full/Examples.lean` types the thunked natural numbers and
`Full/PlainExamples.lean` checks a table over the booleans. See `PLAN.md`.

### The lemmas of the appendix

The appendix proves thm:pure through these lemmas. All of them hold here for every ordered signature.

| Paper | Part | Theorem | File in `LambdaP/` |
| :--- | :--- | :--- | :--- |
| lem:substitution | weakening, substitution, functionality | `Judg.rename`, `Judg.subst`, `Judg.functional` | `Full/Substitution.lean` |
| lem:substitution | elimination of definitions | `DefinesOver.eliminate` | `Stages/Definitions.lean` |
| lem:substitution | the erasure equation, for renamings of constants only | `eraseWith_close` | `Stages/ErasureMap.lean` |
| lem:presupposition |  | `Judg.presupposition`, `Judg.functional`, `Judg.extend` | `Full/Presupposition.lean`, `Full/Substitution.lean`, `Full/Prefixes.lean` |
| lem:confluence |  | `Pars.confluent`, `Conv.symm`, `Conv.trans`, `Conv.subst` | `Raw/Confluence.lean` |
| lem:rawconversion |  | `Judg.conv_raw`, `Judg.conv_fields`, `Judg.reflectRaw` | `Raw/Conversion.lean`, `Raw/Prefix.lean` |
| lem:determinism |  | `Red.deterministic`, `Red.value`, `Steps.unique`, `Blocked.no_value`, `Blocked.app` and the lemmas after it | `Full/Reduction.lean`, `Open/Neutral.lean` |
| lem:unique | for each interpretation | `Interp.unique`, `Interp.expand` | `Full/Laws.lean`, `Open/Laws.lean` |
| lem:per | (1) and (2) | `Per.flip`, `Per.chain`, `Per.head`, `Per.realisers` | `Full/Per.lean`, `Open/Per.lean` |
| lem:per | (3) and (4) | `Real.cast`, `Interp.reflect` | `Full/RealLayout.lean`, `Open/Related.lean` |
| lem:validity | for each interpretation | `Operations.interprets`, `Ordered.operations`, `Ordered.openOperations` | `Full/Fundamental.lean`, `Open/Fundamental.lean` |
| lem:opentables |  | `Judg.reading`, `TypedTable.model` | `Open/Tables.lean` |
| lem:open |  | `Ordered.openInterprets`, `Judg.openEqual`, `TypePath.same` | `Open/Fundamental.lean`, `Open/Heads.lean` |
| lem:contraction | one theorem for each rule | `Judg.betaStep`, `Judg.zetaStep`, `Judg.jStep`, `Judg.branchStep`, `Judg.defaultStep`, `Judg.tableStep`, `Judg.unfoldStep`, `Judg.iotaStep` | `Open/Heads.lean` |
| lem:subject |  | `Judg.subject`, `Conv.typed` | `Open/SubjectReduction.lean` |
| lem:reflection |  | `Judg.reflectTerms`, `Judg.reflectFields`, `Ordered.reflects` | `Open/SubjectReduction.lean` |
| lem:reading |  | `TreeWorld.read` | `Full/TreeRead.lean` |
| lem:closed |  | `Ordered.model`, `Interprets.equality` | `Open/PureTheorem.lean`, `Full/Fundamental.lean` |
| lem:kernel |  | `Ordered.kernel` | `Open/PureTheorem.lean` |
| lem:trees |  | `Judg.realTree`, `Real.unique` | `Full/RealLiteral.lean`, `Full/RealUnique.lean` |
| lem:realisation |  | `Judg.erased`, `Pure.realised` | `Full/RealInduction.lean`, `Open/PureTheorem.lean` |
| lem:readback |  | `Interprets.readback` | `Full/Readback.lean` |

## The source calculus with stages and run facts

`Stages/` states the paper's source calculus on the terms and tables of `Full/`: stratified
signatures with total definitions, structural blocks, mutual partial blocks and run facts, the
rules T-Partial and T-ByRun, erased runtime environments and well-formedness. `PLAN.md` maps each
rule and side condition of the paper to its Lean clause. No rule of `Full/` is changed.

| Paper | Theorem | File in `Stages/` |
| :--- | :--- | :--- |
| thm:pure, for every pure base | `Pure.pureTheorem`, `Base.Formed.pureTheorem` | `../Open/PureTheorem.lean`, `Conservativity.lean` |
| Elimination of definitions (part of lem:substitution) | `DefinesOver.eliminate`, `Unfolds.judg` | `Definitions.lean` |
| lem:witness | `witness_translation`, `witness_consistent` | `Witness.lean` |
| lem:typing | `unroll_typed`, `typing_any_depth`, `WellFormed.unrolled` | `Unrolling.lean`, `Witness.lean` |
| Presentation with auxiliary globals, typed | `WellFormed.presented`, `Presented.expands` | `Presentation.lean`, `Expansion.lean` |
| The erasure identity and eq:square | `erase_identity`, `Presented.total`, `.witness`, `.body` | `ErasureMap.lean`, `Presentation.lean` |
| lem:simulation | `simulation_erased`, `Presented.simulation` | `Simulate.lean` |
| thm:adequacy | `adequacy_without_facts`, `adequacy_refutes`, `adequacy` (with run facts) | `Adequacy.lean` |
| thm:conservativity | `conservativity`, `conservative`, `consistent` | `Conservativity.lean` |
| cor:depths | `conservativity_of_block_depths` | `Conservativity.lean` |
| The example after cor:depths | `TwoBlocks.interpretation`, `TwoBlocks.first_sharp`, `TwoBlocks.second_sharp` | `BlockDepthExample.lean` |
| cor:iff | `conservativity_iff` | `Equivalence.lean` |
| prop:tight | `depth_is_tight` | `Tight.lean` |
| A source case has no recursive result (lines 600 to 602) | `case_accepted`, `rec_refused` | `SourceCase.lean` |
| The remark after prop:tight on a vector of counts | `counts_are_tight`, `no_smaller_depth`, `HasCounts.justified` | `Counts.lean` |
| prop:hits | `counting_references` | `References.lean` |
| The test of sec:lazy as a recursive function, for every `n`: `7 (n + 1)` steps, `n + 2` unfoldings, one unfolding with sharing, true exactly from depth `n` on | `lazy_test`, `lazy_three` | `LazyBlock.lean` |
| The remark after prop:hits: `d + n` references, `d (n + 1)` unfoldings, no constant multiple is a bound | `alias_counts`, `no_multiple_bounds` | `References.lean` |
| prop:cycle | `cyclic_inconsistent`, `not_stratified`, `only_the_body`, `kept_not_formed` | `Cyclic.lean` |
| Remarks after thm:conservativity: depth max N_i, any typed interpretation | `budgets_suffice`, `any_interpretation` | `Remarks.lean` |
| thm:omega, for the union of the finite parts | `union_conservative`, `union_consistent`, `no_standard` | `Omega.lean` |
| The union has no standard whole-calculus set interpretation under the stated minimal laws | `SetModel.Standard.fragment`, `no_set_model` | `SetModel.lean` |
| Each finite part has a whole-calculus set interpretation, without a proof that its types are standard | `finiteModel` | `SetModel.lean` |
| The raw closed-term model is not standard, and its thunked carrier has an element not represented by any quotation | `finiteModel_not_standard`, `finite_lazy_quote_incomplete` | `FiniteObstruction.lean` |
| The uniform statement after thm:omega is refuted, with no run fact | `common_refutes`, `union_refutes`, `union_not_uniform`, `instances_not_uniform` | `Uniform.lean` |
| Every finite part of thm:omega has a standard fragment interpretation | `finite_standard` | `OmegaModel.lean` |
| A standard fragment interface evaluates as `Term.eval` and validates its theory; the union has none, while each finite part has one | `FragmentSemantics.eval`, `FragmentSemantics.validates`, `no_fragment_semantics`, `finite_fragment_semantics` | `FragmentBridge.lean` |
| The runs of thm:omega: `n + 2` unfoldings, linear cost | `check_runs`, `omega_formed`, `has` | `LazyNat.lean` |
| The equation of the unrolling, at every well-formed prefix | `unroll_succ_holds` | `Remarks.lean` |
| Substitution for source judgements (part of lem:substitution) | `Judge.rename`, `Judge.subst` | `Substitute.lean` |
| Higher-order primitives: the typing rule, congruence and unfolding on source arguments | `Offered.typed`, `Offered.equal`, `Offered.unfolds` | `Calls.lean` |
| Higher-order primitives: the runtime body is the erased term, and the rule of evaluation with its cost | `Program.entry_abbreviate`, `higher_eval` | `../Full/Calls.lean` |
| Higher-order primitives: a call realises its type, and its body mentions no partial constant | `RealTerm.call`, `Base.Formed.clean` | `../Full/RealCalls.lean`, `Simulate.lean` |
| A run fact about a primitive whose callback unfolds a partial constant | `called_runs`, `applied_runs`, `stages_conservative`, `depth_zero` | `ExampleCall.lean` |

No theorem of the table has a hypothesis on the base besides that it is formed (`Base.Formed`), in
any order of families, tables and definitions. `ExampleSound.lean` applies them to a signature with
nested run facts, and `ExampleTable.lean` to one whose base has a table which reads an indexed family,
with mutual partial constants which loop and disagree with their witnesses.

`conservativity_of_block_depths` allows a separate depth for each partial block. For every recorded
run fact, `DeepBlocks` asks for a successful unshared run within its budget whose unfolding count in
each block is no greater than that block's chosen depth. The numbering of blocks is fixed for the
whole signature, including its prefixes. The original uniform-depth `conservativity` is derived as
the constant-depth case. `BlockDepthExample.lean` checks two blocks requiring one and two unfoldings
respectively: depths one and two suffice, but reducing either depth makes a recorded fact false,
whatever depth is chosen for the other block.

Differences from the paper's text. A run proof is named by the number of its stage. A stage records
that the erased code of its terms exists. A higher-order primitive of the base is a definition which may
also be called with all its arguments (`Tm.call`): the call is typed as the application and equal to it,
and at runtime it evaluates the arguments and runs the erased term in one step. The rules of the paper,
with a telescope and a term, are derived. The paper has no such constant: here the primitive is also a
defined name, which can be used as a function at the cost of a global and one step for each argument.
A source case with no recursive call is the former `Tm.split`: in the kernel it is typed as the
recursor and equal to it, and its runtime code is a case on the scrutinee. A method which needs a
recursive result at runtime has no code there, and is written with the recursor or a structural block.

## What is not proved

The pure target in `Pure/` differs from the paper's:

- conversion is untyped (a common reduct), so the conclusions are untyped
  conversions. every derivation of the typed presentation is a derivation here,
  but the conclusion is weaker than a typed equality.
- the data are booleans, natural numbers, the empty type, identity and
  well-founded trees, not arbitrary mutual indexed families.
- there are no total definitions, primitives or literals, and constructor
  fields are never dropped.
- abstractions carry no domain, and the abstraction rule asks for the codomain
  to be a type.

- `Derives` has no rule for general inductive families. Accessibility
  recursion and the thunked trees are proved rule by rule in
  `Realisability.lean` but are not constructors of `Derives`.
- `Derives` has no universe variables, and its types are Lean types in `Type`.
- A derivation is given in Lean; nothing translates the concrete syntax of λP
  or of Ambiguos into derivations.
- The model gives the denotation of a boolean. It does not give the paper's
  adequacy theorem, which concludes definitional equality in λP.
- `SetModel.lean` defines a whole-calculus interpretation with only the laws used by the proof;
  it does not require products to be functions. `no_set_model` excludes standard interpretations
  under these minimal laws. `finiteModel` shows each finite part has an interpretation under the
  same definition, but it is not proved that any finite part has one with `SetModel.Standard`.
  `finiteModel_not_standard` proves that the raw quotient model cannot meet those hypotheses.
- thm:interp, thm:converse and thm:unroll, about Lean's own type theory, are proved in `../lean-theory`.
- Nothing is proved about Lean's compiler.
- Nothing relates these definitions to the Haskell implementation.
