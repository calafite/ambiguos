# Design of the mechanisation

How the Lean development is set up, why, and how it corresponds to
`paper/metatheory.tex`. The list of results with their theorems and files is in
[`README.md`](README.md). This document replaces a dated work log of about 1300
lines, which is in the git history (`git show 82dad43:mechanisation/PLAN.md`).

Paths are relative to `LambdaP/` unless they say otherwise.

## Status

Every theorem, proposition and corollary of the paper about its own calculus is
proved, and so are the lemmas of the appendix, except that the erasure equation of
lem:substitution is proved in part. The base is any base that is formed. What is
outside is listed under [Not proved](#not-proved). The theorems about Lean's type theory
(thm:interp, thm:converse, thm:unroll) are in the separate package
[`../lean-theory`](../lean-theory/README.md).

`Pure/` is a finished warm-up with untyped conversion and fixed type formers.
`Full/` supersedes it. It stays because it is small and complete by itself.

## Design decisions

### Syntax and judgements

- Conversion is the paper's typed judgemental equality. Typing, equality and the
  judgements on spines are one inductive over an index for the form of the
  judgement, so each metatheorem is one induction.
- Declarations of inductive families are data: closed telescopes for parameters,
  indices and fields. Terms carry argument spines, and a telescope is instantiated
  by simultaneous substitution.
- Products, abstractions, applications, lets and constructor fields carry a mark
  which says whether the argument is retained at runtime.
- Each elimination has one level for its motive. Methods are written with explicit
  binders for the fields and the induction hypotheses.
- Literals are natural numbers. The labels of a literal case are distinct, and its
  default branch has one premise for each remaining literal, so a derivation can
  be infinite (see [Notes for the paper](#notes-for-the-paper)).
- Erasure targets the expressions of `Basic.lean`, so the untyped simulation of
  `Simulation.lean` is reused as it is. Tags of constructors are coded globally.
  Erasure is a partial function on raw syntax, so `Pure` and the stages also
  record that the code exists.

### Primitives

- The table of an atomic primitive is keyed on trees without the parameters of
  their constructors (`Skeleton`, `Tm.skeleton`, `Primitive.lookup`). If the keys
  had parameters, a table could tell an alias from its expansion although the two
  are convertible. `Full/PrimitiveAlias.lean` holds this case.
- A table over data reads its arguments as canonical trees, and the whole signature
  must prove no new equality between index terms of the prefix of the table
  (`ReflectsIndices`). That is why the proof for an arbitrary base needs the open
  interpretation described below.

### The closed model

- The model is a partial equivalence relation on closed terms, with deterministic
  weak head reduction. A semantic type is determined by the value its type reduces
  to, and a universe refers to lower levels only.
- The relation and the realisers at a family are inductives with an index for the
  mode (a value, a list of fields, a function over a telescope), so recursion
  stays strictly positive.
- Three fields of the semantic types are there for a reason which is not obvious:
  `Sem.shape` separates products, families and literals, `Sem.parts` with
  `TypePath` lets a method be typed through a conversion, and `Sem.nest` with
  `Nest` gives the induction through nested types when the parameters are spelled
  differently.

### Observation types

- An observation type has one head (a family or a literal type) for each type on
  its paths, and the condition is on reduction steps (`FirstStep`,
  `FirstOrderWith`). It implies the earlier condition on paths
  (`FirstOrderWith.paths`).
- `Decoding` is stated at typed constructor trees only. An erased abstraction,
  application or let can also erase to a tree, so a statement at every term with
  that erasure would be wrong.

### The source calculus

- `Stages/Source.lean` states the source calculus over the terms and tables of
  `Full/`. No rule of `Full/` is changed.
- The evaluator and the scope of run facts are parameters (`Calculus`). `strict` is
  the calculus of the paper. The relaxed calculus of prop:cycle changes only the
  scope (`cyclicScope`).
- Every translation of the paper (by witnesses, by unrolling, by auxiliary globals,
  elimination of definitions) is one operation, `Tm.close`, which replaces constants
  and run proofs by closed terms. `Translates` is the condition at each kind of
  declaration under which it preserves every judgement (`Translates.judg`).
- A run proof is named by the number of its stage (`Tm.byRun i`), not by its boolean,
  so two facts about one boolean have two proofs.
- The placeholders of a block are constants without an unfolding rule, not context
  variables. The booleans are family 0 of the base.
- A method of a structural block or of a source case must be written as abstractions,
  because its clause is read under them. `Method.short_refused` and
  `Method.long_formed` show that a method given as a variable is refused and its
  expansion accepted, so no function is lost.

### Source cases

The paper lowers a source case without recursive calls to a runtime case. The kernel
has only the recursor. `Tm.split` has the arguments of the recursor and three rules:
`split` (the typing of the recursor), `splitCong`, and `splitElim` (equal to the
recursor with the same arguments). One weak head step, `Red.split`, turns it into the
recursor.

Its runtime code is a case on the scrutinee whose branches bind the retained fields
only. A recursive result has no code, so a method which needs one at runtime has no
erasure and must be written with the recursor or a structural block. The realisation
is in `Full/RealClauses.lean` and `Full/RealSplit.lean`. `Stages/SourceCase.lean` shows
why the distinction matters: for `q Zero = q Zero`, `q (Succ m) = True` the facts at
successors hold with a source case (`case_accepted`), none holds with the recursor
(`rec_refused`), and the kernel proves the two bodies equal (`bodies_equal`).

### Higher-order primitives

An operation is a definition of the base with a calling convention, given by the
signature table `operations`. `Tm.call g marks a` applies it to a full tuple. The rules
are `call` (it has every type of the application), `callCong` and `callApps` (it is
equal to the application). Its erasure is `hprim g` on the retained arguments, which
evaluates them, binds them in the body and charges one step.

- The rules in the paper's form, with a telescope and a term, are derived in
  `Full/Calls.lean` and, for source arguments, in `Stages/Calls.lean`. The latter needs
  substitution for source judgements (`Judge.subst`).
- The call is not elaborated away, because the simulation keeps exact step counts.
- A stage adds no operation. If every total definition could be called, the pure
  extensions would have operations the base lacks, and cor:iff would be about a
  larger calculus than the paper's.
- The same definition is also a constant, usable as a curried function at the cost of
  a global and one step for each argument. The paper has no such constant. A signature
  which does not use it has the same judgements and runs.

### Counting references

`Referenced` has the rules of the sharing evaluator `Shared` with a second number, one
for every reference to a partial constant, whether it is computed or found in the
table. `shared_iff_referenced` shows that the runs are the same, and
`Referenced.deterministic` that a run has one such number. In `counting_references`,
"false at a depth" is `FalseAt`: the target at that depth proves the negation of the
translated equation, which is stronger than having no proof of it.

### Two versions of the lazy test

`Stages/LazyBlock.lean` has the test of sec:lazy as a structural block, as the paper
writes it: `7 (n + 1)` steps and `n + 2` unfoldings, so 28 steps and five unfoldings at
three. `Stages/LazyNat.lean`, used for thm:omega, defines it with the recursor: the same
unfoldings, `11 (n + 1)` steps. The kernel term is the same.

## Rules and side conditions of the paper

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

The conditions on the declarations of the base (families, definitions, atomic tables and
operations) are `Ordered` and `Pure` in `Full/`.

## Proof routes

### thm:pure

1. Raw confluence (`Raw/`). Every typed equality is a raw conversion, and later
   declarations prove no new raw conversion between typed terms of a prefix
   (`Judg.reflectRaw`).
2. An interpretation with blocked terms, over every formed context (`Open/`). A type
   whose weak head reduction stops at a variable or a waiting table call is
   interpreted too. It claims nothing about canonical forms, so it does not need the
   tables to be total, and exists for every ordered signature
   (`Ordered.openInterprets`, `Judg.openEqual`).
3. It gives the injectivity of type formers which each contraction needs, hence
   subject reduction for open terms (`Judg.subject`).
4. So two terms of a prefix which the whole signature proves equal are equal in the
   prefix (`Judg.reflectTerms`), and in particular `Ordered.reflects`.
5. With that, tables read their arguments and the closed model exists for every ordered
   signature (`Ordered.model`, `Ordered.kernel`).
6. Realisation of erasure by induction on typing (`Judg.erased`, `Pure.realised`),
   readback of a runtime value as a typed constructor tree (`Interprets.readback`),
   and the whole theorem (`Pure.pureTheorem`).

`Full/` also has direct proofs for special classes of signatures, which do not use
`Raw/` or `Open/`: `Ordered.plainModel`, `Ordered.unindexedModel`,
`Ordered.literalTablesModel`, `Pure.plain_pure`, `Pure.literal_realisation`,
`Pure.pure_unindexed`, `Pure.pure_early`. They are all instances of `Ordered.model`,
`Pure.realised` or `Pure.pureTheorem`.

The files of `Open/` follow those of `Full/` with the same name one by one, without
realisers and with a case for blocked terms. A change to one usually needs the same
change in the other.

### thm:conservativity

1. Definitions can be eliminated (`DefinesOver.eliminate`).
2. Depth zero is the translation by witnesses (`witness_translation`), and each
   iterate `unroll` has the translated type (`unroll_typed`).
3. The same target is presented with auxiliary globals, one for each depth (`present`,
   and `dagger` for t†). There `|t†| = |t|†` (`erase_identity`) and the runtime bodies
   satisfy eq:square (`WellFormed.presented`).
4. The untyped simulation then applies (`Presented.simulation`).
5. Induction on stages: at a run fact the recorded run is simulated, and thm:pure in the
   presentation of the prefix gives the equation (`WellFormed.settled`).
6. `conservativity`, and cor:iff by `conservativity_iff` for any evaluator which
   simulates.

Two differences from the paper's proof. The kernel claims of thm:pure are needed only at
the base, for the last sentence of lem:witness and for consistency, because the
definitions of the target are eliminated. cor:iff is proved at each fixed base.

## Not proved

- A decoding is constructed for plain families only (`plain_decoding`). With omitted
  fields there need not be one, since the value has lost the field. For parameters,
  indices and dependent fields none is constructed. thm:adequacy takes the decoding as a hypothesis, as the
  paper does.
- The erasure equation of lem:substitution is proved only for translations which rename
  constants (`eraseWith_close`, `erase_identity`).
- No finite part of thm:omega is shown to have a *standard* set interpretation of the
  whole calculus. `finiteModel` gives an interpretation, `finiteModel_not_standard`
  shows that this one is not standard, and `finite_standard` covers the fragment only.
- Nothing is proved about Lean's compiler, or about the agreement of Lean's kernel with
  the declarative theory.
- Nothing relates these definitions to the Haskell implementation, and nothing translates
  concrete syntax into derivations.

No other work is planned on the calculus itself.

## Notes for the paper

No statement was found false, and no premise was added to a rule. These points were
found on the way and concern how the paper says things.

Already in the text of the paper:

- The union of thm:omega is defined by its finite parts, because a derivation with a
  default branch on literals can be infinite and use a different fact in each premise.
- Operations belong to the base, with their typing and conversion, and only retained
  arguments are evaluated.
- A decoding is stated at typed constructor trees, and one of the base serves every pure
  extension (`Decoding.define`, `quote_in_base`).
- A table over data after an indexed family relies on lem:reflection.
- cor:iff assumes only that a run has finitely many unfoldings, and the remark after
  prop:tight uses one constant at different arguments.

Possible simplifications or precisions, none an error:

- The last sentence of lem:witness and the consistency in thm:conservativity need thm:pure
  at the base only.
- Expanding the auxiliary globals at depth k uses lem:typing at every depth up to k
  (`unrollAt_typed`). The lemma covers this, but the proof does not say it.
- Canonicity holds at every member of a family, not only at `Bool`.
