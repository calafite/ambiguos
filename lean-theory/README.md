# Theorems about Lean's own type theory

This package proves the general theorems of `paper/metatheory.tex` about Lean's declarative type
theory, over the judgement of [Lean4Lean](https://github.com/digama0/lean4lean). It is separate from
`mechanisation/`, which has no dependencies.

```sh
lake build
```

The build ends with an audit (`Audit.lean`), which fails if any declaration of the package uses an
axiom besides `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

| Result | Theorem | File |
| :--- | :--- | :--- |
| Interpretation: contexts, typing and equality | `interpretation` | `Interpretation.lean` |
| Conservativity when an interpretation exists | `Interpretation.conservative` | `Interpretation.lean` |
| Infinite chains: it is enough that every finite initial part has an interpretation | `Chain.conservative`, by `Chain.finite` | `Chain.lean` |
| Each iterate of a block has the translated type | `iterate_typed` | `Unrolling.lean` |
| Conservativity by unrolling, for an adequate evaluator | `unrolling`, `unrolling_conservative` | `Unrolling.lean` |
| The example after the theorem: the depth of a fact must cover the earlier facts, over a consistent base | `Dependency.depth_covers_dependencies` | `Dependency.lean` |
| An explicit well-formed base with booleans and equality | `booleans_ordered`, `booleans_has` | `Explicit.lean` |
| Necessity: over a base with choice, a conservative extension by declarations without universe parameters has an interpretation | `necessity` | `Necessity.lean` |
| So such an extension is conservative exactly when it has an interpretation | `conservative_iff` | `Necessity.lean` |
| This base is consistent if the judgement with no constants does not prove `∀ P : Prop, P`, and the example over it | `booleans_consistent`, `Dependency.explicit` | `Consistency.lean` |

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
`Lean4Lean.Theory.Typing.Strong` and the modules below them are built. No source of Lean4Lean is
copied into this repository.
