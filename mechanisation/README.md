# Mechanisation of λP and certificates for Lean

Lean 4.37.1, core and `Std` only, no Mathlib. Companion to
`paper/metatheory.tex`.

```sh
lake build
```

`lake build` builds two libraries. `LambdaP` holds the results: no `sorry`, no
added axiom, no `native_decide`, and at most `propext`, `Classical.choice` and
`Quot.sound`. `CertifyTests` holds the inputs of the certificate command: it
calls `native_decide` on purpose, substitutes dishonest runtime code and states
a false axiom. Never import it.

## What is proved

| Result | Theorem | File |
| :--- | :--- | :--- |
| Simulation with step counts, no depth-zero global reached | `simulation`, `simulation_ground` | `Simulation.lean` |
| Fundamental theorem: every derivable expression is realised by its denotation | `Derives.sound` | `Derivation.lean` |
| Run facts of derivable programs hold at every depth at least the unfolding count | `run_fact_derived` | `Derivation.lean` |
| A partial function carried through the whole argument | `Countdown.test_holds` | `Countdown.lean` |
| A sharing run has an unshared run with the same value | `Shared.unshare`, `run_fact_shared` | `Sharing.lean`, `Realisability.lean` |
| A sharing run which stores counts with its values computes the unshared unfolding count exactly | `Counted.replay` | `Replay.lean` |
| The count of a sharing run is not a depth bound | `shared_count_unsound` | `Examples.lean` |
| Nor is the number of all references of a sharing run, hits included | `SharedHits.too_shallow` | `SharedHits.lean` |
| Thunked natural number: 28 steps and 5 unfoldings at three; depth one false, depth three true | `lazy_counts`, `lazy_shallow`, `lazy_three` | `Examples.lean` |
| Tightness of the depth bound, for every count | `depth_tight` | `Examples.lean` |
| The two runs behind the cyclic run fact | `dropped_runs`, `kept_diverges` | `Cycle.lean` |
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

It refuses inductive families which mention a partial constant, facts which
the kernel cannot compute (opaque primitives such as `mixHash`, `Float` aside,
and definitions by well-founded recursion on a measure which is not a natural
number), and any axiom besides the three standard ones.

## What is not proved

- `Derives` has no rule for general inductive families. Accessibility
  recursion and the thunked trees are proved rule by rule in
  `Realisability.lean` but are not constructors of `Derives`.
- There are no universe variables, and types are Lean types in `Type`.
- A derivation is given in Lean; nothing translates the concrete syntax of λP
  or of Ambiguos into derivations.
- The model gives the denotation of a boolean. It does not give the paper's
  adequacy theorem, which concludes definitional equality in λP.
- Nothing is proved about Lean's compiler.
- Nothing relates these definitions to the Haskell implementation.
