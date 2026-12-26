# Theorems about Lean's own type theory

This package proves the general theorems of `paper/metatheory.tex` about Lean's declarative type
theory, over the judgement of [Lean4Lean](https://github.com/digama0/lean4lean). It is separate from
`mechanisation/`, which has no dependencies.

```sh
lake build
```

The build ends with `Audit.lean`. It fails if any declaration of the package uses an axiom besides
`propext`, `Classical.choice` and `Quot.sound`, so an unfinished theorem of Lean4Lean cannot be used
unnoticed. It also compares the types of the 11 constants for booleans, equality, truth, existence
and choice with the constants of the same name in Lean 4.37.1.

## Over which definition of Lean's theory

The judgement is `Lean4Lean.VEnv.IsDefEq`: sorts, products, abstraction, application, beta, eta, proof
irrelevance, constants at equivalent universe levels, and the equations of the environment. An
environment is a set of constants with universe parameters and a set of closed typed equations. The
base `E` is any environment which is `Ordered`: each constant has a type and each equation is typed,
in some order of declaration. Sequences are written with the latest declaration first.

## What is proved

| Result | Theorem | File in `LeanTheory/` |
| :--- | :--- | :--- |
| thm:interp: contexts, typing and equality | `interpretation` | `Interpretation.lean` |
| Conservativity when an interpretation exists | `Interpretation.conservative` | `Interpretation.lean` |
| Infinite chains: it is enough that every finite initial part has an interpretation | `Chain.conservative`, by `Chain.finite` | `Chain.lean` |
| thm:converse, for a base with `Exists`, `True` and choice | `necessity` | `Necessity.lean` |
| Such an extension is conservative exactly when it has an interpretation | `conservative_iff` | `Necessity.lean` |
| The hypotheses of thm:converse hold together in an explicit example | `claims_example` | `ChoiceExample.lean` |
| Each iterate of a block has the translated type | `iterate_typed` | `Unrolling.lean` |
| thm:unroll, for an adequate evaluator | `unrolling`, `unrolling_conservative` | `Unrolling.lean` |
| The hypotheses of thm:unroll hold together in an explicit example | `Dependency.conservative` | `Explicit.lean` |
| The example after thm:unroll, over a consistent base: the depth must cover the earlier facts | `Dependency.depth_covers_dependencies` | `Dependency.lean` |
| An opaque boolean added to a consistent base is not provably true | `Dependency.opaque_unprovable` | `Dependency.lean` |
| The explicit base of the example is consistent if the judgement with no constants does not prove `∀ P : Prop, P` | `booleans_consistent`, `Dependency.explicit` | `Consistency.lean` |

## Differences from the paper

- The judgement of Lean4Lean does not say that its context is well formed. So `interpretation` has
  this as a hypothesis, and only its first conclusion uses it.
- `necessity` names the constants which it needs: `True`, `True.intro`, `Exists`, `Exists.intro`,
  `Classical.choose` and `Classical.choose_spec`, at their types in Lean. The paper's theorem speaks
  of any well-formed `E`, which need not declare them.
- `necessity` uses conservativity only for propositions with no universe parameters.
- The evaluator is an abstract relation "accepts `b` with `u` unfoldings", and its adequacy is a
  hypothesis. Each run fact of the signature must be accepted with at most `k` unfoldings.

## What is not covered

- Inductive declarations. Their well-formedness is a `sorry` in Lean4Lean at this commit. Families,
  constructors and recursors can be constants and equations of `E`, but it is not proved that an
  environment which Lean accepts is `Ordered`.
- An inductive family declared after the inert declarations.
- Consistency. The example after thm:unroll assumes a consistent base. `Dependency.explicit` reduces
  this to the judgement with no constants, whose consistency is not proved here.
- The remark that the maximum of the counts over the dependencies of a fact is enough. `unrolling`
  applies to these dependencies if they are a well-formed signature by themselves, and that is not
  proved.
- The algorithm of Lean's kernel, the compiler, the evaluator, and `native_decide`.

## Dependencies

| Package | Version | Licence |
| :--- | :--- | :--- |
| Lean4Lean, by Mario Carneiro | commit `d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436` | Apache 2.0 |
| Batteries | `v4.37.0` | Apache 2.0 |

The toolchain is Lean 4.37.1. At the pinned commit Lean4Lean names Lean 4.36.0 and Batteries
v4.36.0. The `lakefile.toml` here requires Batteries v4.37.0 itself, and a requirement of the root
package has priority over the same requirement of a dependency. The file `lean-toolchain` of the root
package selects the compiler, and `fixedToolchain` stops `lake update` from changing it. So nothing in
Lean4Lean is edited, and `lake-manifest.json` fixes both commits. Only `Lean4Lean.Theory.VDecl`,
`Lean4Lean.Theory.Typing.Strong`, `Lean4Lean.Theory.Typing.Meta` and the modules below them are
built. No source of Lean4Lean is copied into this repository.
