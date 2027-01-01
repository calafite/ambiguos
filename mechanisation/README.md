# Mechanisation of the metatheory

Lean 4 proofs for `paper/metatheory.tex`: a dependent type theory with partial
constants and run facts (λP) is conservative over its pure part. The folder also has
`#certify`, a command which applies the same construction to Lean theorems proved with
`native_decide`.

- [Build and trust](#build-and-trust)
- [Where things are](#where-things-are)
- [What is proved](#what-is-proved), by statement of the paper
- [Differences from the paper](#differences-from-the-paper)
- [What is not proved](#what-is-not-proved)
- [Certificates](#certificates)

[`PLAN.md`](PLAN.md) explains the design and maps each rule and side condition of the
paper to its Lean clause. thm:interp, thm:converse and thm:unroll, about Lean's own type
theory, are proved in a separate package, [`../lean-theory`](../lean-theory/README.md).

## Build and trust

Lean 4.37.1, core and `Std` only, no Mathlib.

```sh
lake build
```

This builds two libraries and an audit:

- `LambdaP` holds the results. It has no `sorry`, no added axiom and no
  `native_decide`, and uses at most `propext`, `Classical.choice` and `Quot.sound`.
- `LambdaPAudit` checks the axioms of every declaration in the `LambdaP` modules.
- `CertifyTests` holds the inputs of the certificate command. It calls `native_decide`
  on purpose, substitutes dishonest runtime code and states a false axiom. Never
  import it.

## Where things are

| Path | Content |
| :--- | :--- |
| `LambdaP/*.lean` | The erased language and its step-counted evaluation, the untyped simulation, sharing runs, and realisability over Lean's own types |
| `LambdaP/Full/` | The pure target as in the paper: judgements, families, primitives, the closed model, erasure and its realisation |
| `LambdaP/Raw/` | Confluence of raw reduction, and its restriction to a prefix of the signature |
| `LambdaP/Open/` | The interpretation with blocked terms, subject reduction, reflection, and thm:pure for every base |
| `LambdaP/Stages/` | The source calculus with stages and run facts, and the main theorems |
| `LambdaP/Pure/` | A finished warm-up with untyped conversion and fixed type formers, superseded by `Full/` |
| `LambdaP/Certify.lean`, `CertifyTests/` | The certificate command and its tests |
| `evaluation/` | [The command on theorems of public packages](evaluation/README.md) |

Start with `LambdaP/Full/Judgement.lean` (the pure rules), `LambdaP/Stages/Source.lean`
(the source calculus) and `LambdaP/Stages/Conservativity.lean` (the main theorem).

## What is proved

### The source calculus

`Stages/` states the paper's source calculus on the terms and tables of `Full/`:
stratified signatures with total definitions, structural blocks, mutual partial blocks
and run facts, the rules T-Partial and T-ByRun, erased runtime environments and
well-formedness.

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
| A source case has no recursive result | `case_accepted`, `rec_refused` | `SourceCase.lean` |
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

No theorem of the table has a hypothesis on the base besides that it is formed
(`Base.Formed`), in any order of families, tables and definitions. `ExampleSound.lean`
applies them to a signature with nested run facts, and `ExampleTable.lean` to one whose
base has a table which reads an indexed family, with mutual partial constants which loop
and disagree with their witnesses.

`conservativity_of_block_depths` allows a separate depth for each partial block. For every recorded
run fact, `DeepBlocks` asks for a successful unshared run within its budget whose unfolding count in
each block is no greater than that block's chosen depth. The numbering of blocks is fixed for the
whole signature, including its prefixes. The original uniform-depth `conservativity` is derived as
the constant-depth case. `BlockDepthExample.lean` checks two blocks requiring one and two unfoldings
respectively: depths one and two suffice, but reducing either depth makes a recorded fact false,
whatever depth is chosen for the other block.

### The pure target and the appendix

`Full/` states the pure target as the paper does: typed judgemental equality, arbitrary
mutual indexed families, marks, primitives, literals and definitions.
`Full/Statement.lean` states thm:pure in full (`PureTheorem`: the kernel claims and
`Adequate`, with `Observation`, `Decoding` at constructor trees and `Realisation`). It is
proved for every pure program, in any order of families, tables and definitions, by
`Ordered.model`, `Pure.realised` and `Pure.pureTheorem` in `Open/PureTheorem.lean`.

Adequacy holds for every decoding (`Ordered.adequate_of_model` in `Full/Adequacy.lean`). A
decoding itself is constructed for plain signatures only (`plain_decoding` in
`Full/Quote.lean`: no parameters or indices, and fields which are literals, earlier plain
members or binder free recursion) and instantiated at the booleans in
`Full/BoolAdequacy.lean`.

The appendix proves thm:pure through these lemmas. Except for the erasure equation, which
is proved for renamings of constants only, they hold here for every ordered signature.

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

### The erased language, sharing and denotations

| Result | Theorem | File in `LambdaP/` |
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

Realisation is a partial-correctness predicate: it speaks of successful runs only, so an
expression with no run realises every element of every type. `run_fact_derived` is not
vacuous for this reason, because it assumes a successful source run and the simulation
produces a target run.

## Differences from the paper

- A run proof is named by the number of its stage.
- A stage records that the erased code of its terms exists.
- A higher-order primitive of the base is a definition which may also be called with all
  its arguments (`Tm.call`). The call is typed as the application and equal to it, and at
  runtime it evaluates the arguments and runs the erased term in one step. The rules of
  the paper, with a telescope and a term, are derived. The paper has no such constant:
  here the primitive is also a defined name, which can be used as a function at the cost
  of a global and one step for each argument.
- A source case with no recursive call is the former `Tm.split`. In the kernel it is typed
  as the recursor and equal to it, and its runtime code is a case on the scrutinee. A
  method which needs a recursive result at runtime has no code there, and is written with
  the recursor or a structural block.

## What is not proved

About the calculus of the paper:

- The erasure equation of lem:substitution is proved for renamings of constants only.
- No decoding is constructed beyond plain signatures.
- `SetModel.lean` defines a whole-calculus interpretation with only the laws used by the
  proof; it does not require products to be functions. `no_set_model` excludes standard
  interpretations under these minimal laws. `finiteModel` shows that each finite part has
  an interpretation under the same definition, but it is not proved that any finite part
  has one with `SetModel.Standard`. `finiteModel_not_standard` proves that the raw quotient
  model cannot meet those hypotheses.

About the realisability development (`Derives`):

- It has no rule for general inductive families. Accessibility recursion and the thunked
  trees are proved rule by rule in `Realisability.lean` but are not constructors of
  `Derives`.
- It has no universe variables, and its types are Lean types in `Type`.
- A derivation is given in Lean; nothing translates the concrete syntax of λP or of
  Ambiguos into derivations.
- The model gives the denotation of a boolean. It does not give the paper's adequacy
  theorem, which concludes definitional equality in λP. That theorem is the one in
  `Stages/Adequacy.lean`.

About the warm-up in `Pure/`, which differs from the paper's pure target:

- Conversion is untyped (a common reduct), so the conclusions are untyped conversions.
  Every derivation of the typed presentation is a derivation here, but the conclusion is
  weaker than a typed equality.
- The data are booleans, natural numbers, the empty type, identity and well-founded trees,
  not arbitrary mutual indexed families.
- There are no total definitions, primitives or literals, and constructor fields are never
  dropped.
- Abstractions carry no domain, and the abstraction rule asks for the codomain to be a type.

Outside the development:

- Nothing is proved about Lean's compiler.
- Nothing relates these definitions to the Haskell implementation.

## Certificates

`LambdaP/Certify.lean` defines `#certify`, which rebuilds Lean theorems resting on
`native_decide` facts about `partial` definitions. It is a program, not a theorem: what it
produces is checked by the kernel, and nothing is claimed about when it succeeds.

It refuses inductive families which mention a partial constant and any axiom besides the
three standard ones. It fails on facts whose evaluation needs a step the kernel cannot
take, as in the examples with the opaque `mixHash`.

`CertifyTests/Examples.lean` lists what it accepts and what it must refuse, and
`CertifyTests/Stress.lean` holds the larger cases. [`evaluation/`](evaluation/README.md)
reports what it did on 61 facts of public packages.
