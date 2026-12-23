# Mechanisation of λP

Lean 4 (core library only, no Mathlib). Companion to `paper/metatheory.tex`.

```sh
lake build
```

No `sorry`, no added axiom, no `native_decide`. The theorems use `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

| Result | Theorem | File |
| :--- | :--- | :--- |
| Simulation with step counts (paper, Lemma 3), including that no depth-zero global is reached | `simulation`, `simulation_ground` | `Simulation.lean` |
| A shared-global run has an unshared run with the same value | `Shared.unshare` | `Sharing.lean` |
| The unfolding count of a shared run is not a depth bound | `shared_count_unsound` | `Examples.lean` |
| Thunked natural number: 28 steps and 5 unfoldings at three; depth one gives false, depth three true | `lazy_counts`, `lazy_shallow`, `lazy_three` | `Examples.lean` |
| Tightness of the depth bound, for every count | `depth_tight` | `Examples.lean` |
| A successful run of a closed boolean denotes true in every deep enough unrolling | `run_fact_sound`, `run_fact_shared` | `Realisability.lean` |
| The model content of Theorem 3: each finite family of run facts holds at one depth, no element satisfies all, the uniform statement is false | `finite_facts`, `not_uniform`, `omega_split` | `Thunked.lean` |
| The runs of Proposition 2: with the projection erased the inner run succeeds, with it kept the block has no successful run | `dropped_runs`, `kept_diverges` | `Cycle.lean` |

`Realisability.lean` proves, one typing rule at a time, that erasure preserves
realisation in a model given by Lean's own types. It covers dependent products
with kept and erased arguments, `let`, booleans, naturals, W-types with
thunked children, `Prop` with proof erasure, subsingleton elimination of
equality, well-founded recursion with an erased `Acc` proof, and quotients.

## What is not proved

- There is no syntax of typing derivations, so no single theorem says that
  every well-typed term of a calculus is realised. A term is covered when it
  is assembled from the rules above.
- General indexed and mutual inductive families are not covered.
- The model gives consistency (the boolean is true in the model). It does not
  give the paper's Theorem 1, which concludes definitional equality, and it
  does not give syntactic conservativity.
- The stage induction over a whole signature, mutual partial blocks in
  `realises_unrolling`, the typed half of Proposition 2, and the
  conservativity of the infinite signature in Theorem 3 over a typed calculus
  are not mechanised.
- Nothing relates these definitions to the Haskell implementation.
