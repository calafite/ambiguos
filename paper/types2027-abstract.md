# Running What the Kernel Cannot Unfold: Adequacy and ω-Inconsistency for Opaque Partial Definitions in Dependent Type Theory

*TYPES 2027 Extended Abstract*

## 1. The Dilemma of Opaque Partial Definitions

Dependent type theories increasingly separate logical justification from runtime execution for general-recursive definitions. In Lean 4, a `partial` definition is elaborated with a `Nonempty` codomain witness, kept opaque during kernel conversion, and compiled directly to its recursive body [lean4manual]. This preserves logical consistency (`⊬ Void`), yet leaves open a central semantic question: what guarantees that the compiled program agrees with any sound model of the type theory?

In December 2025, a Lean Zulip thread on partial function semantics crystallized this tension [leanzulip2025]. Mario Carneiro observed that any finite proof makes finitely many partial calls, suggesting an interpretation that "iterates it big times" (`F^k(w)` for a large `k`). Mirek Olšák countered with `LazyNat` (a strictly positive inductive type of thunked natural numbers) and a nonstandard inhabitant `nonstandard : Unit → LazyNat`, arguing that a "fully faithful semantics doesn't exist", while Hanson noted that no standard set-theoretic model validates arbitrary unfolding. Native-evaluation primitives sharpen this risk: Lean issue #16887 documented a soundness bug from `partial_fixpoint` interacting with `native_decide` [lean16887].

We resolve this tension in `λ_P`, the core calculus of Ambiguos, a dependently typed language with an independent Core kernel and a Perceus-style reference-counted LLVM backend. Rather than unfolding `partial` definitions in conversion or trusting unstratified reflection, `λ_P` pairs total `Inhabited` witnesses with a non-dependent mutual restriction and a stratified, closed, pure, step-bounded reflection primitive `byRun`. We establish: (1) runtime adequacy for first-order data via finite unrolling `F^k(w)` under a step-count invariant (Theorem 1), (2) conservativity and consistency of stratified nested `byRun` over MLTT (Theorem 2), and (3) ω-inconsistency via `LazyNat` alongside a non-standard ultraproduct model and a proof that open `byRun` is unsound (Theorem 3).

## 2. The Calculus λ_P: Witnessing, Opacity, and Stratified `byRun`

`λ_P` extends predicative MLTT (with inductive families, `Id`, `J`, `Void`, `Abort`, and primitive `Int`) with:

1. **Opaque `partial` definitions with non-dependent mutual groups.** A declaration `partial p : A_p := F_p` requires an acyclic total witness `w_p : A_p` checked strictly prior to `p`. In conversion (`≡`), `p` has no δ-rule `p ≡ F_p`. If `p` lies in a mutual clique `M`, no `q ∈ M` may mention any `r ∈ M` in its type `A_q`; otherwise finite unrolling breaks typing: `partial A : Type := Bool` (witness `Unit`) and `partial x : A := x` (witness `Unit`) yield `F^1(x) = Unit ∉ Bool = F^1(A)`.
2. **Stratified, closed, pure `byRun`.** Given closed `b : Bool` (`FV(b) = ∅`) free of IO primitives and active mutual definitions, strict call-by-value evaluation `evalStrict` runs `|b|` under a step budget `N` (default `10^6`). If it returns `True` in `s <= N` steps, the kernel records `(b, s)` and types `byRun b : Id Bool b True`. Both `partial` and `byRun` are opaque under conversion; `byRun` erases to `()`.

## 3. Metatheory: Adequacy, Conservativity, and ω-Inconsistency

For a signature `Σ_0 = (D, Σ_T, Σ_P, ∅)` without `byRun`, define the `k`-step unrolling per stratum: `F^0(p) = w_p` and `F^(k+1)(p) = F_p[F^k / Σ_P]`.

**Lemma 1 (Typing and Conversion Preservation).** For every `k >= 0`, if `Σ_0 ; Γ ⊢ t : A` then `D, Σ_T ; Γ[F^k] ⊢ t[F^k] : A[F^k]` in pure MLTT, and similarly for `≡`.

Call-stack depth does not bound `k` for higher-order closures. In `LazyNat`, `nonstandard u = LS nonstandard` pops its frame at depth 1, yet `hasAtLeast 3 (nonstandard Unit)` forces four sequential unrollings. We instead track the step-count invariant `j >= k - t >= 1`, where `t` is strict steps taken and `j` is the minimum unrolling index inside every reachable runtime closure.

**Lemma 2 (Step-Count Lockstep Simulation).** If strict CBV evaluation of `|t|` under `|Σ_T ∪ Σ_P|` returns `v` in `s` steps, then for all `k >= s + 1`, strict evaluation of `|t[F^k]|` under `|Σ_T|` returns `v' ~_1 v` in `s` steps (`v' = v` on first-order data).

A call-by-name refinement justifies compiler dead-code elimination when only total, non-trapping primitives (`isTotalNonTrapping`) are droppable. Composing both lemmas with total erasure adequacy yields:

**Theorem 1 (Runtime Adequacy for First-Order Data).** If `Σ_0 ; ∅ ⊢ t : A` for a pure first-order inductive type `A` and strict evaluation of `|t|` terminates in `s` steps with canonical value `v`, then `D, Σ_T ; ∅ ⊢ t[F^(s+1)] ≡ valToTerm(v) : A` in pure MLTT, and `Σ_0 ⊬ Id A t v'` for any `v' ≠ v`.

**Theorem 2 (Conservativity and Consistency of Stratified Nested `byRun`).** For a stratified signature `Σ = (D, Σ_T, Σ_P, Σ_R)` with recorded facts `(b_1, N_1), ..., (b_m, N_m)`, let `K = max_i N_i + 1`. Mapping each `p ∈ Σ_P` to `F^K(p)` and `byRun b_i` to `Refl Bool True` embeds `Σ` into pure predicative MLTT while preserving erasure (`|byRun b_i| = |Refl| = ()`). Thus `Σ` is conservative over MLTT and consistent (`⊬ Void`).

**Theorem 3 (ω-Inconsistency via `LazyNat`).** Let `Σ_ω^+` extend `LazyNat` with `has_m : Id Bool (hasAtLeast (Succ^m Zero) (nonstandard Unit)) True` for every `m ∈ ℕ` (each provable by `byRun`). Then `Σ_ω^+` is consistent, conservative over MLTT, and satisfied by an ultraproduct `∏_N M_N / U`, yet admits **no ω-model** in `Set`: `⟦nonstandard⟧(★)` would lie in the inductive set `⟦LazyNat⟧` with finite rank `r ∈ ℕ`, refuting `has_(r+1)`. Moreover, open `byRun` under `n : Nat` is inconsistent with finite unrolling at `n = K`.

## 4. Implementation, Benchmarks, and Related Work

Ambiguos enforces Theorems 1 to 3 in elaboration, Core validation (`check --core --trust`), LCNF simplification (`isTotalNonTrapping`), inlining (`hasSelfLoopJoin`), LLVM codegen (omitting `mustprogress` / `willreturn` [compcertssa, llvmub]), and Perceus reuse (`AMB_RTS_FORCE_SHARE`). All runs below were executed on `Linux 6.18.67_1 x86_64` (`+RTS -M1g -RTS`):

| Artifact | Outcome | Measured footprint / timing |
| --- | --- | --- |
| 7 soundness exploit probes | Rejected (exit 1) | Witness, positivity, ctor, occurs, univ, open/unstratified `byRun` |
| `lazynat_core.amb` | Core verified | 1 partial (`nonstandard`), 1 `byRun` (`steps = 28, k >= 29`) |
| `bench_collatz_byrun.amb` | Core verified | 1 partial (`collatzHitsOne`), `n = 27` (`steps = 1643, k >= 1644`) |
| `bench_prime_kernel.amb` | Accepted (`Refl`) | `n = 25013`: median `1525.09 ms` (mean `1526.66 ms`) |
| `bench_prime_byrun.amb` | Accepted (`byRun`) | `n = 25013`: median `72.37 ms` (mean `71.63 ms`), `21.07x` faster; `partial constants: (none)`, `steps = 225109, k >= 225110` |
| `lazynat_native.amb` | Native + RC verified | Identical stdout (`ok`) with/without `AMB_RTS_FORCE_SHARE` |

**Related Work.** Lean 4 [lean4manual, lean16887] and Isabelle `partial_function` [krauss2010, haftmann2010] separate logical axioms from executable code, while ACL2 `encapsulate` / `defattach` [acl2] attaches executable implementations to constrained witnesses. Mixed total/partial calculi include Trellys [trellys], System DE/DCOI [dcoi], Danielsson and Geng [danielsson2025], Hippogriff [hippogriff2026], and Thibault and Pit-Claudel [thibault2026]. MetaCoq [metacoq2020, forster2024] proves total erasure adequacy, while Monniaux and Boulmé [compcertssa], Rheinbach and Bajpai (`QED_LEAF`) [qedleaf2026], and Mahmud [mahmud2026] study fuel axioms and verified computational leaves. Our work pins down the step-count unrolling invariant, stratification discipline, and ω-inconsistency boundary for opaque `partial` definitions.

## References

- [lean4manual] L. de Moura et al. *The Lean 4 Language Reference Manual* (`partial`, `Nonempty`, `native_decide`), 2024 to 2026.
- [leanzulip2025] M. Carneiro, M. Olšák, and Hanson. Lean Zulip: *Possible semantics for partial functions*, Dec. 2025.
- [lean16887] Lean 4 Issue #16887. *`partial_fixpoint` and `native_decide` soundness*, GitHub `leanprover/lean4`.
- [qedleaf2026] F. Rheinbach and R. Bajpai. *Re-checking the Lean formalization of the Riemann Hypothesis: QED_LEAF, a release gate for Lean 4 with a proved decision policy*, arXiv:2612.17783, 2026.
- [mahmud2026] Y. Mahmud. *How much can you trust a Lean 4 hardware proof? Trust boundaries, ecosystem audit, and certificate-checking costs*, arXiv:2612.19369, 2026.
- [compcertssa] D. Monniaux and S. Boulmé. *The Trusted Computing Base of the CompCert Verified Compiler*, ESOP 2022.
- [metacoq2020] M. Sozeau et al. *Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq*, POPL 2020.
- [forster2024] Y. Forster, M. Sozeau, and N. Tabareau. *Verified Extraction from Coq to OCaml*, PLDI 2024.
- [thibault2026] S. Thibault and C. Pit-Claudel. *Verified Compilation Modulo Custom Type and Function Implementations*, arXiv:2612.07505, Dec. 2026.
- [danielsson2025] N. A. Danielsson and Y. Geng. *A Formalization of Opaque Definitions for a Dependent Type Theory*, TyDe 2025.
- [hippogriff2026] P. Lynch and S. Staton. *Hippogriff: a semantic approach to uniting core and modules*, arXiv:2608.19728, Aug. 2026.
- [trellys] C. Casinghino et al. *Combining proofs and programs (Trellys)*, POPL 2014.
- [dcoi] Y. Liu and S. Weirich. *System DE / DCOI*, ICFP 2023 / POPL 2025.
- [krauss2010] A. Krauss. *Partial and nested recursive function definitions in Isabelle/HOL*, 2010.
- [haftmann2010] F. Haftmann and T. Nipkow. *Code Generation via Higher-Order Rewrite Systems*, FLOPS 2010.
- [acl2] M. Kaufmann and J S. Moore. *Encapsulate and Defattach in ACL2*.
- [llvmub] LLVM Language Reference Manual (`mustprogress` and `willreturn` attributes).
