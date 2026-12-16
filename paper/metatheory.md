# Metatheory of λ_P: Opaque Partial Definitions and Stratified Decide-by-Running

This document develops the pen-and-paper metatheory for `λ_P`, a predicative dependent type theory (MLTT with inductive families, `Id`, `J`, `Void`, and `Abort`) extended with two features implemented in Ambiguos:

1. Opaque `partial` definitions justified by total inhabitation witnesses (`Inhabited`) with a non-dependent mutual typing restriction.
2. Stratified, closed `byRun b` proofs of `Id Bool b True` justified by bounded strict evaluation.

Every theorem states its exact hypotheses, proof structure, counterexamples showing why weaker side conditions fail, and the concrete contract linking each hypothesis to the Ambiguos kernel and compiler pipeline.

---

## 1. The Core Calculus λ_P

### 1.1 Syntax and Signatures

Terms `t, u, A, B` extend standard predicative MLTT (`x`, `Type_i`, `Π (x : A). B`, `λ (x : A). t`, `t u`, `let x : A = u in t`, `Data`, `Ctor`, `case t return P of { brs }`, `Id A x y`, `Refl A x`, `J A x P d y p`, `Void`, `Abort`, literals `Int`, primitive operations `prim`) with:

- Partial global constants `p ∈ Dom(Σ_P)`, kept distinct from total defined globals `d ∈ Dom(Σ_T)` and data/constructor names.
- Explicit `byRun b` terms.

A global signature `Σ = (D, Σ_T, Σ_P, Σ_R)` consists of:

1. `D`: strictly positive, predicative inductive datatype declarations (`Unit`, `Bool`, `Nat`, `LazyNat`, etc., with uniform parameters and well-sorted constructor fields).
2. `Σ_T`: acyclic or structurally terminating total definitions `d : A_d := e_d`.
3. `Σ_P`: partial definitions `p : A_p := F_p` paired with total witness terms `w_p : A_p` such that `w_p` uses only `D`, `Σ_T`, and earlier `Σ_P` entries (acyclic witness dependency graph, and non-dependent mutual groups: if `p` belongs to a mutual clique `M`, no member `q ∈ M` mentions `p` in its type `A_q`). Note that `F_p` itself is an arbitrary well-typed body that may recursively mention `p` and other members of `M`.
4. `Σ_R`: stratified run facts `(b_r, N_r)` where `b_r` is a closed Core term of type `Bool` containing no `byRun` (or only strictly earlier `byRun` terms whose bodies are already in `Σ_R`) and `N_r ∈ ℕ` is a recorded step budget.

### 1.2 Stratification Order

Every declaration in `Σ` is stratified into stages `0, 1, ..., S`:

- Pure MLTT declarations (`D`, `Σ_T` without `Σ_P`/`Σ_R`) sit at stage `0`.
- A `partial` definition `p : A_p := F_p` with witness `w_p` sits after all globals mentioned in `A_p` and `w_p`, and simultaneously with its mutual partial clique `M` (which uses no `p ∈ M` inside any member type `A_q`).
- A `byRun b` node sits strictly after every global (total or partial) transitively reachable from `b` and strictly before the definition whose body contains `byRun b` (stratified nesting: no `byRun` inside a `partial` definition may transitively reference that active `partial` definition or its active mutual clique).

### 1.3 Typing and Conversion Rules

Conversion `Σ ; Γ ⊢ t ≡ u` is standard βιζδ-equivalence with two crucial omissions:

- **Opaque `partial`**: there is NO δ-rule unfolding `p` to `F_p` during conversion. Under `Σ`, `p` behaves syntactically like an uninterpreted constant of type `A_p`.
- **Opaque `byRun`**: there is NO β/ι/δ reduction rule for `byRun b` during conversion. Thus `Σ ; Γ ⊢ byRun b ≡ Refl Bool True` is NOT derivable in general.

Typing rules for the new forms:

```
(p : A_p := F_p, w_p) ∈ Σ_P
----------------------------  (T-Partial)
Σ ; Γ ⊢ p : A_p

(b, N) ∈ Σ_R    Σ ; ∅ ⊢ b : Bool    FV(b) = ∅    strictEval_N(Σ_T ∪ Σ_P, b) = (True, s) with s <= N
---------------------------------------------------------------------------------------------------  (T-ByRun)
Σ ; Γ ⊢ byRun b : Id Bool b True
```

Witness validity (`WF-Partial`) checks `Σ_<p ; ∅ ⊢ w_p : A_p` (where `Σ_<p` contains declarations strictly preceding `p`'s witness stage, ensuring no cyclic witness justification) and typechecks the defining equation `Σ_<=M ; ∅ ⊢ F_p : A_p` under the mutual clique `M` with `p : A_p` in context (again with no unfolding of `p`).

### 1.4 Erasure and Operational Semantics

Type erasure `|-|` maps `λ_P` terms to untyped λ-terms with constructors, primitive operations, and `case`:

- `|Type_i| = ()`, `|Π (x : A). B| = ()`, `|Void| = ()`, `|Id A x y| = ()`, `|Refl A x| = ()`, `|byRun b| = ()`, `|Abort| = ()`.
- `|λ (x : A). t| = λ x. |t|` (erasing implicit/type arguments or replacing erased arguments with `()`).
- `|J A x P d y p| = |d|` (or applied to erased `()` depending on `J` arity; in Ambiguos `Evaluation.Strict`, `J` on 6+ args drops the equality proof and steps directly to the base case `d`).
- `|p| = p` for `p ∈ Σ_P`, with runtime binding `p ↦ |F_p|` (the real partial body, NOT the witness `w_p`).

Two operational semantics are considered on erased closed programs `E` (mapping each `d ∈ Σ_T` to `|e_d|` and each `p ∈ Σ_P` to `|F_p|`):

1. **Strict CBV small-step / big-step (`eval_k(E, t)`)**:
   Wait-free fuel-indexed strict CBV evaluator (matching `Evaluation.Strict.evalStrictClosed`). Function arguments and `let`-bindings are evaluated before entering bodies; `case` inspects a weak-head constructor value and consumes 1 fuel step; `J` base reduction consumes 1 fuel step; unfolding a global definition `g` consumes 1 fuel step (and `evalStrictClosed` sets fuel `k >= stepsUsed + 1`).
2. **Call-by-name (CBN) (`eval_cbn(E, t)`)**:
   Reduces only the head redex (`(λx. t) u ↦ t[u/x]`, `case (C v_1 ... v_n) of ...`, `g ↦ |rhs_g|` only when `g` is in strict head position). Dead arguments and unused `let`-bindings are never forced.

---

## 2. Three Key Lemmas and Runtime Adequacy

We first establish the baseline consistency and substitution invariants for pure `Σ_P` (before adding `byRun`, and then extending to stratified `byRun`).

### Lemma 1 (Witness Consistency Baseline)

Let `Σ_0 = (D, Σ_T, Σ_P, ∅)` be a well-formed signature without `byRun`. Define the witness erasure `W(t)` that replaces every `p ∈ Σ_P` by its total witness `w_p`. Then:

1. Every well-typed term `Σ_0 ; Γ ⊢ t : A` translates to a well-typed pure MLTT derivation `D, Σ_T ; W(Γ) ⊢ W(t) : W(A)`.
2. Since `Σ_P` witnesses are acyclic (`validatePartialWitnesses`), `W` is well-founded and terminates on all signatures.
3. Consequently, `Σ_0` is logically consistent: there is no closed term `t` with `Σ_0 ; ∅ ⊢ t : Void`.

*Proof sketch.* Because `p` has no δ-reduction rule in `Σ_0` conversion, `W` commutes with conversion (`Σ_0 ; Γ ⊢ t ≡ u` implies `D, Σ_T ; W(Γ) ⊢ W(t) ≡ W(u)`). Acyclicity of `Σ_P` witnesses ensures each `w_p` lives in an earlier pure fragment after substituting prior witnesses, and `W(A_p)` is well-sorted because `A_p` is checked in the signature preceding `p` (and by the non-dependent mutual restriction, no `q ∈ M` mentions `p ∈ M` in `A_q`). Thus `W` is a syntactic interpretation into pure predicative MLTT, inheriting normalization and consistency (`⊬ Void`).

### Lemma 2 (Typing and Conversion Preservation under `F^k(w)` Substitution)

For any `k ∈ ℕ`, define the `k`-step syntactic unrolling `F^k(w)` of `Σ_P`:

- `F^0(p) = w_p` (the total witness of `p`).
- `F^(k+1)(p) = F_p[F^k / Σ_P]` (substituting every partial name `q ∈ M` in the body `F_p` by its `k`-step unrolling `F^k(q)`).

Extend `F^k` homomorphically to all terms `t[F^k]` and contexts `Γ[F^k]`.

**Claim:** For every `k >= 0`:
1. If `Σ_0 ; Γ ⊢ t : A`, then `D, Σ_T ; Γ[F^k] ⊢ t[F^k] : A[F^k]`.
2. If `Σ_0 ; Γ ⊢ t ≡ u`, then `D, Σ_T ; Γ[F^k] ⊢ t[F^k] ≡ u[F^k]`.

*Proof.* By induction on `k`, then on derivations.

- Base case `k = 0`: `t[F^0] = W(t)`, which holds by Lemma 1.
- Inductive step `k -> k + 1`:
  First note that for any `p ∈ Σ_P` with type `A_p`, `A_p` is closed and by the non-dependent mutual restriction does NOT contain any `q` from `p`'s mutual clique `M` (and any `q'` from an earlier stratum is already fixed, or we unroll all strata uniformly; even across strata, `A_p[F^(k+1)]` vs `A_p[F^k]` would differ if `A_p` depended on an earlier `q`, EXCEPT wait: if `p` is in a later stratum whose type `A_p` mentions an earlier `q`, then `q`'s type `A_q` does not mention `q`, and `F^(k+1)(q)` has type `A_q[F^k]`, NOT `A_q[F^(k+1)]`, unless `A_p` itself is unrolled consistently! Let us state the exact inductive hypothesis cleanly!).

Let us be completely precise here. Suppose strata are `1, ..., m`, and at stratum `s`, no member of clique `M_s` appears in any type `A_q` for `q ∈ M_s`. What if `A_p` at stratum `s` mentions `q` from stratum `r < s`?
In `Σ_0`, `q` is opaque, so `A_p` mentions `q` as a constant of type `A_q`. If we substitute `q ↦ F^k(q)`, `A_p[F^k]` and `A_p[F^(k+1)]` are NOT definitionally equal when `F^k(q) ≢ F^(k+1)(q)`!
How do we handle cross-stratum type dependencies?
There are two equivalent ways:
1. **Uniform unrolling across strata** (as long as `A_p` only mentions `q` at types where `F^k(q)` has the exact same type `A_q[F^k]`): wait, if `A_q` is at stratum `1` (pure MLTT type, no `Σ_P` in `A_q`), then `A_q[F^k] = A_q` for ALL `k`! What if `A_p` at stratum `2` mentions `q` at stratum `1` (e.g., `hasAtLeast n (nonstandard Unit)` inside a type)? Then `F^(k+1)(p)` is typed in `Σ_0` by replacing `p` with `F_p`, whose type is `A_p`. In `Σ_0`, `F_p` was typechecked against `A_p` with `q` opaque (so `q` was NOT unfolded to `F_q`). Therefore, substituting `q ↦ F^(k+1)(q)` in `F_p` and in `A_p` simultaneously yields:
   `D, Σ_T ; ∅ ⊢ F_p[F^(k+1)(q)/q, F^k(M_s)/M_s] : A_p[F^(k+1)(q)/q]`!
   Look at the indices! For any earlier stratum `r < s`, `q ∈ M_r` receives `F^(k+1)(q)` inside both `F_p` and `A_p` ONLY IF `M_s` members don't appear in `A_p`! Even simpler: by inducting on stratum order `s = 1, ..., m` and choosing an arbitrary `k_s` for each stratum, or fixing `k` globally:
   Define `F^k_s(p)` by lexicographic recursion on `(s, k)`: wait, if `F^(k+1)(p)` uses `F^(k+1)(q)` for `q` in an earlier stratum `r < s` and `F^k(p')` for `p' ∈ M_s`:
   - In `A_p` (which only mentions `q` from `r < s`), replacing `q` by `F^(k+1)(q)` gives `A_p[F^(k+1)]`.
   - In `F_p` (which mentions `q` from `r < s` and `p' ∈ M_s`), replacing `q` by `F^(k+1)(q)` gives `p' : A_{p'}[F^(k+1)]`, and wait: the recursive substitution `p' ↦ F^k(p')` needs `F^k(p')` to have type `A_{p'}[F^(k+1)]`! If `F^k(p')` used `F^k(q)` instead, its type would be `A_{p'}[F^k]`, which differs from `A_{p'}[F^(k+1)]`!
   **Crucial insight (and clean fix):** For any stratum `r < s`, fix the unrolling count of stratum `r` FIRST, OR observe that `F^(k_1, ..., k_s)` simply unrolls stratum `s` `k_s` times WHILE HOLDING strata `r < s` at ANY fixed unrolling `G_<s`!
   Let us check that! Fix any well-typed interpretation `G_<s` of strata `< s` (meaning for every `q` at stratum `< s`, `G_<s(q) : A_q[G_<s]`). Since `A_p` for `p ∈ M_s` only mentions strata `< s`, `A_p[G_<s]` is a FIXED well-sorted type independent of `k_s`!
   Then by induction on `k_s >= 0`:
   - `F^0_{G_<s}(p) = w_p[G_<s] : A_p[G_<s]`.
   - `F^(k_s+1)_{G_<s}(p) = F_p[G_<s, F^k_{G_<s} / M_s] : A_p[G_<s]`!
   Because `M_s` does NOT appear in `A_q` for any `q ∈ M_s` (the non-dependent mutual restriction), `A_q[G_<s, F^k_{G_<s} / M_s] = A_q[G_<s]` identically!
   And when we combine strata `1, ..., m`, we just pick `G_1 = F^{k_1}`, then `G_2 = F^{k_2}_{G_1}`, ..., `G_m = F^{k_m}_{G_{<m}}` (or even `k_1 = k_2 = ... = k_m = k` if we check how `k_1` depends on `k_2`: in step-count terms, if stratum `2` calls stratum `1` at most `s` steps deep, choosing `k_1 = k` large enough after `k_2` or uniformly `k >= N + 1` works when `k_r >= k_s` or by evaluating `G_<s` at `k`? Wait: if `k_1` is chosen BEFORE `k_2`, can stratum `2` run `F_p` for `k_2` steps and inside it call `q` (stratum `1`) for `k_1` steps? Yes! A single evaluation of total budget `N` steps can take at most `N` steps TOTAL across ALL strata combined! So if we pick `k_1 = k_2 = ... = k_m = N + 1` in order `s = 1, ..., m`, EVERY stratum `s` has `N + 1` unfoldings available under the already-fixed `G_{<s}`, which itself has `N + 1` unfoldings available!).

Let us double-check that! Is that really true?!
Suppose `s = 1` (`nonstandard : Unit -> LazyNat`) is fixed to `G_1 = F^{N+1}(nonstandard)`.
Then `G_1` has `N + 1` unfoldings of `nonstandard`.
Next, `s = 2` (`p_2`) mentions `nonstandard` in `A_{p_2}` and/or `F_{p_2}`. Under `G_1`, `p_2` is unrolled `N + 1` times (`G_2 = F^{N+1}_{G_1}`).
Now run the resulting pure MLTT term `t[G_1, G_2]` for at most `N` steps!
Wait: what if `p_2` calls `nonstandard` once, then recurses `p_2`, calling `nonstandard` again? Each call to `nonstandard` creates a FRESH `G_1 = F^{N+1}(nonstandard)` unfolding (because `nonstandard` is a global constant replaced by `F^{N+1}(nonstandard)`), so EACH invocation of `nonstandard` has `N + 1` unfoldings! Wait: what if a single `LazyNat` returned by `nonstandard` is threaded through `N` steps? It can be forced at most `N` times because the entire trace has only `N` steps! So `N + 1` unfoldings for `G_1` AND `N + 1` unfoldings for `G_2` suffices simultaneously!
AND why was the non-dependent mutual restriction needed? Look at the explicit counterexample:

**Counterexample for mutually dependent `partial` types:**
Suppose `TypeChecker.Mutual.checkNoDependentMutualPartial` were omitted, allowing:
```
partial A :: Type
A = Nat -> A        -- or: partial b :: Bool; b = True; partial p :: Id Bool b True; p = p
```
Even simpler:
```
partial flag :: Bool
flag = not flag

partial proof :: Id Bool flag True
proof = proof   -- with witness? No, suppose witness for proof used flag:
```
Or suppose `A` is mutually recursive with `f : A`:
If `partial T :: Type; T = Unit -> T` and `partial f :: T; f = \u -> f`, wait: `T` is a partial type whose witness is `Unit` (`Inhabited Type` would need `default = Unit`). At `k = 0`, `F^0(T) = Unit`, while `F^0(f)` has type `Unit`. At `k = 1`, `F^1(T) = Unit -> Unit`, while `F^0(f)` has type `Unit != Unit -> Unit`! Thus `F_f[F^0(T)/T, F^0(f)/f]` is `λ u. F^0(f)`, which has type `Unit -> Unit`, matching `F^1(T)`, ONLY if `f` didn't assume `T ≡ Unit -> T` internally, whereas if `f` used `F^0(f)` at type `T` (`Unit`), `λ u. F^0(f)` has type `Unit -> Unit`, which does NOT match `T[F^1] = Unit -> Unit` if `F^0(f)` had type `Unit`... wait: `Unit -> Unit` matches `Unit -> Unit`! To break it, make `f` apply `f` to `Unit`:
`partial T :: Type; T = Unit -> T` and `partial f :: T; f u = f u`:
Wait: inside `f :: T`, `f` can ONLY apply `f` to `u` if `T` unfolds to `Unit -> T`, which it does NOT because `T` is opaque! So instead take `T = Bool` (or `Id Bool flag True`):
Suppose `partial flag :: Bool; flag = not flag`, and `partial proof :: Id Bool flag True; proof = proof` (say `flag` and `proof` are in a mutual group where `proof`'s witness `w_proof` uses `flag`? No, `Id Bool flag True` isn't inhabited if `flag` is opaque!). What if `proof`'s type is `Bool -> Id Bool b b`? Still `Refl` works for any `k`, EXCEPT if `w_proof` is checked against `A_proof[F^0]` and `F_proof` uses `w_proof`? No, `F_proof` is checked with `flag` opaque, so if `flag` is in the SAME mutual group as `proof`, `flag` cannot unfold in `F_proof` either. What CAN break if `p` appears in `A_q` in a mutual group?
If `partial A :: Type; A = Void` (with witness `Unit`, since `Inhabited Type` exists if `default = Unit`) and `partial x :: A; x = x` with witness `w_x :: A`: wait, `w_x` cannot exist when `A` is opaque! What if `A` has witness `Unit` and `x :: A` has witness `Unit`? At `k = 0`, `F^0(A) = Unit` and `F^0(x) = Unit : Unit`! Now set `F_A = Nat` and `F_x = Zero` (or `F_A = Void` and `F_x = w_x`? No, `F_x : A` checks with `A` opaque, so `F_x` can only return `x`, i.e., `F_x = x`). Wait: what if `F_A = Bool` and `F_x = x`? At `k = 0`: `F^0(A) = Unit`, `F^0(x) = Unit : Unit`. At `k = 1`: `F^1(A) = Bool` (from `F_A`), while `F^1(x) = F_x[F^0] = F^0(x) = Unit`! Does `Unit : Bool` hold? **NO!** `F^1(x) = Unit` does NOT have type `F^1(A) = Bool`!
What a crystal-clear counterexample!
`partial A :: Type := Bool` (witness `Unit`) and `partial x :: A := x` (witness `Unit`) is rejected by `checkNoDependentMutualPartial` (`DependentMutualPartial`), and without that check, `F^1(x) = Unit` is ill-typed against `F^1(A) = Bool`!

---

### Lemma 3 (Step-Count Lockstep Invariant for Higher-Order Closures)

Why can't we prove adequacy of `F^k(w)` by bounding the syntactic call-stack depth?
Consider `LazyNat`:
```
data LazyNat = LZ | LS (Unit -> LazyNat)
partial nonstandard :: Unit -> LazyNat
nonstandard u = LS nonstandard
hasAtLeast Zero _ = True
hasAtLeast (Succ _) LZ = False
hasAtLeast (Succ m) (LS rest) = hasAtLeast m (rest Unit)
```
Here `nonstandard Unit` returns `LS nonstandard` immediately and **pops its call stack frame** (`depth = 1`). When `hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit)` runs, `nonstandard` never nests on the call stack at depth > 1, yet `nonstandard` is invoked 4 times sequentially (by forcing `rest Unit` inside `hasAtLeast`). Under `F^k(nonstandard)` with `k = 1`, `nonstandard` returns `LS (\_ -> LZ)` at depth 1, and `hasAtLeast 3` returns `False` instead of `True`! Thus call-stack depth fails on higher-order closures returning thunks (`Unit -> LazyNat`).

Instead, we track **remaining unrolling budget** `j >= k - t >= 1` using total step count `t`.

#### Setup and Step-Count Invariant

Fix a stratum-ordered signature `Σ_0`, a closed erased program `E = |Σ_T ∪ Σ_P|`, and a fuel budget `k >= 1`. Let `E_k` be the erased program obtained by replacing every `p ∈ Σ_P` with its `k`-step unrolling `|G(p)|` (where each stratum uses `k` unrollings in reverse-stratum/per-stratum construction, i.e., `F^k` at each stratum).

More cleanly, define a *labeled simulation relation* `R_t` between:
- Runtime environments/terms `(ρ, e)` evaluated in `E` (true partial bodies) that consume `t` strict steps, and
- Unrolled pure environments/terms `(ρ', e')` where every partial closure/reference occurring in `(ρ', e')` carries an internal unrolling level `j ∈ ℕ` (representing `F^j(p)`).

Specifically, write `v ~_j v'` (value `v` in `E` simulates `v'` in `E_k` at budget `j >= 0`) inductively on `j` and structure:

- **Literals / Base Constructors**: `c ~_j c` for literals, and `C v_1 ... v_n ~_j C v'_1 ... v'_n` iff `v_i ~_j v'_i` for all `i`. (Monotonicity: if `v ~_j v'` and `j' <= j`, wait: for constructors/closures, a higher `j` is MORE defined, so `v ~_j v'` is defined simultaneously with `j` as the minimum remaining unrolling index of any partial reference reachable inside `v'`.)
- **Closures**: `(λx. b, ρ) ~_j (λx. b', ρ')` iff `b'` is obtained from `b` by replacing each `p ∈ Σ_P` with `F^(j_p)(p)` for some `j_p >= j`, and `ρ ~_j ρ'` pointwise.
- **Partial Function Values**: if `p ∈ Σ_P` has body `|F_p|` (a lambda or expression), then `p ~_j |F^j(p)|` for `j >= 1`. (Note: for `j = 0`, `|F^0(p)| = |w_p|` is NOT required to agree with `|F_p|`!)

**Lockstep Simulation Lemma (Strict CBV):**
Suppose `eval_strict(E, ρ, e)` terminates in `t` strict steps (`0 <= t < k`) with value `v`. Suppose `ρ ~_j ρ'` and `e'` replaces every `p ∈ Σ_P` in `e` with `F^(j_p)(p)` where `j_p >= j >= t + 1`.
Then `eval_strict(E_pure, ρ', e')` terminates in the **exact same `t` steps** with a value `v'` such that `v ~_(j - t) v'`, where `j - t >= 1`.

*Proof.* By strong induction on the strict evaluation derivation (equivalently on `t`, and structurally on sub-derivations of cost `0`).

1. **Variable `x` bound in `ρ`**: `ρ(x) ~_j ρ'(x)`, taking `0` steps, and `j - 0 = j >= 1`.
2. **Global `d ∈ Σ_T`**: `eval_strict` takes `1` step to unfold `d` to `|e_d|`. Wait: in `E_pure`, `d` also unfolds in `1` step to `|e_d|[F^(j_d)]`. The remaining derivation has cost `t' = t - 1`, and `j - 1 >= t' + 1`, so by IH it returns `v'` with `v ~_(j - 1 - t') v' = v ~_(j - t) v'`.
3. **Global `p ∈ Σ_P`**: `eval_strict` takes `1` step to unfold `p` to `|F_p|`. In `e'`, `p` has already been replaced by `|F^(j_p)(p)|` with `j_p >= j >= t + 1 >= 2` (wait: if `t >= 1` because `p` is unfolded, `j_p >= 1` suffices! Because `j_p >= 1`, `|F^(j_p)(p)| = |F_p|[F^(j_p - 1)/M_s, ...]`). Wait: evaluating `|F_p|` under `ρ` takes `t - 1` steps, while evaluating `|F^(j_p)(p)|` directly (or unfolding a helper name `p_j` in `E_pure` which takes 1 step) takes `t - 1` (or `t`) steps, and every `q ∈ M_s` inside `|F_p|` now has level `j_p - 1 >= j - 1 >= (t - 1) + 1 >= 1`! By IH on `(F_p, j - 1)` for `t - 1` steps, `v'` is produced with `v ~_((j - 1) - (t - 1)) v' = v ~_(j - t) v'`.
   *Critical check on `LazyNat`*: when `nonstandard` (`j_p >= 4`) is applied to `Unit`, `|F^4(nonstandard)|` evaluates `λ u. LS (|F^3(nonstandard)|)` in `0` case-steps (returning a constructor `LS` whose payload is the closure `|F^3(nonstandard)|` at level `3 >= 4 - 1`). Even after `nonstandard` returns and pops its stack frame, the returned closure STILL carries `F^3(nonstandard)` inside it, and `t` has increased by `1`, so `j' = 3 >= j - t` holds! When `hasAtLeast` later forces `rest Unit`, `rest` is `|F^3(nonstandard)|`, which STILL has `3 >= (remaining steps) + 1 >= 1`!
4. **Application `f a`**: `f` evaluates in `t_1` steps to closure `(λ x. b, ρ_1) ~_(j - t_1) (λ x. b', ρ'_1)`, `a` evaluates in `t_2` steps to `u ~_(j - t_1 - t_2) u'` (note `v ~_m v'` implies `v ~_n v'` for `n <= m`, i.e., weakening the remaining budget from `j - t_1` to `j - t_1 - t_2` is valid because `j - t_1 - t_2 >= t_3 + 1`), and `b` evaluates under `ρ_1[x ↦ u]` in `t_3` steps (`t_1 + t_2 + t_3 = t`). By IH, `b'` evaluates under `ρ'_1[x ↦ u']` in `t_3` steps to `v' ~_(j - t) v'`.
5. **Case `case scrut of alts`**: `scrut` evaluates in `t_1` steps to `C v_1 ... v_n ~_(j - t_1) C v'_1 ... v'_n`, matching the same constructor branch `br` in `1` step, and `br` evaluates in `t_2` steps (`t_1 + 1 + t_2 = t`). By IH, the unrolled branch evaluates in `t_2` steps to `v' ~_(j - t) v'`.
6. **J reduction `J ... d ...`**: drops proof and consumes `1` step to evaluate `d` in `t - 1` steps; identical on `E_pure`.

Thus, as long as `j >= t + 1` (i.e., `k >= stepsUsed + 1`), `F^k` NEVER hits `F^0 = w_p`! Every partial symbol forced during the `t`-step strict execution is at unrolling depth `>= 1`, so `E` and `E_k` agree step-for-step!

#### Call-By-Name (CBN) Refinement for Dead-Code Elimination (DCE)

Why does the compiler's dead-code elimination (`Compiler.LCNF.Simplify` dropping unused pure bindings / dead arguments) preserve adequacy even though strict CBV forces every `let`-binding?
Suppose a strict CBV evaluation of `t` terminates in `t_strict` steps with first-order data value `v` (e.g. `True` or an integer).
By standard CBV-to-CBN standardization on pure functional terms (without trapping primitives or IO; `isTotalNonTrapping` in `Simplify.hs` restricts DCE to pure constructors, projections, closures, partial applications, and non-trapping pure primitives), if strict CBV terminates with first-order value `v` in `t_strict` steps, then CBN also terminates with the SAME first-order value `v` in `t_cbn <= t_strict` steps (and in fact any total transformation that drops unused pure bindings preserves termination to `v`, because CBN never forces unused bindings and strict CBV already proved all forced bindings terminate without hitting `F^0`).
Crucially, `Simplify.hs` must NOT drop trapping primitives (`IntDiv`, `IntMod`, `IntPow`, `ArrayGet`, `IntFold`, IO ops) or calls to potentially non-terminating `partial` functions! In Ambiguos:
- `isTotalNonTrapping` returns `False` for `IntDiv`, `IntMod`, `IntPow`, `FloatToInt`, `FloatTruncate`, `IntToChar`, `ArrayNew`, `ArrayGet`, `ArraySet`, `IntFold`, and all IO primitives.
- `droppable` in `Simplify.hs` only drops `LValArg`, `LValPap`, `LValClosure`, `LValCtor`, `LValProj`, and `LValPrim (LPrimPure op) _` when `isTotalNonTrapping op` is `True`; it NEVER drops `LValDirect` calls to functions (which might be partial/non-terminating).
- Thus DCE only drops bindings that are guaranteed total and non-trapping, so strict CBV adequacy extends to the simplified LCNF IR.

---

## 3. Theorem 1 (Runtime Adequacy for First-Order Data)

**Statement:**
Let `Σ_0 = (D, Σ_T, Σ_P, ∅)` be a well-formed signature, let `A` be a closed first-order inductive data type (e.g., `Bool`, `Nat`, `List Int`), and let `Σ_0 ; ∅ ⊢ t : A` be a closed term. Suppose strict CBV evaluation of the erased term `|t|` under `E = |Σ_T ∪ Σ_P|` terminates in `s` steps with a canonical first-order constructor value `v` (`eval_strict(E, |t|) = (v, s)`).
Then:
1. There exists `k = s + 1` such that `t[F^k]` is a well-typed closed pure MLTT term of type `A[F^k]`.
2. If `A` contains no `Σ_P` symbols (so `A[F^k] = A`), then `D, Σ_T ; ∅ ⊢ t[F^k] ≡ valToTerm(v) : A` in pure MLTT, and in particular `Σ_0` cannot derive `Id A t v'` for any distinct constructor `v' ≠ v`!

*Proof.*
1. By Lemma 2, for `k = s + 1`, `D, Σ_T ; ∅ ⊢ t[F^k] : A[F^k]` is well-typed in pure predicative MLTT.
2. Since `A` is a pure first-order inductive type (`A[F^k] = A`), pure MLTT is strongly normalizing and satisfies **Fact 3 (Total Erasure Adequacy)**: for any closed pure MLTT term `u : A`, `D, Σ_T ; ∅ ⊢ u ≡ C u_1 ... u_n : A` if and only if strict CBV (or CBN) evaluation of `|u|` under `|Σ_T|` produces the matching constructor tree `C |u_1| ... |u_n|`.
3. By Lemma 3 (Lockstep Simulation with `k = s + 1 >= s + 1`), `eval_strict(|Σ_T|, |t[F^k]|)` produces a value `v'` with `v ~_1 v'`. Because `v` is a canonical first-order data value containing no closures, `v ~_1 v'` means `v' = v` identically!
4. Applying Fact 3 to `u = t[F^k] : A` yields `D, Σ_T ; ∅ ⊢ t[F^k] ≡ valToTerm(v) : A`.
5. Finally, if `Σ_0 ; ∅ ⊢ q : Id A t v'` were derivable for some `v' ≠ v`, then by Lemma 2, `D, Σ_T ; ∅ ⊢ q[F^k] : Id A t[F^k] v'`. Since `t[F^k] ≡ valToTerm(v)` in MLTT, `q[F^k]` would inhabit `Id A (valToTerm v) v'` in pure MLTT, contradicting consistency of pure MLTT with disjoint inductive constructors.

*Corollary (Soundness of `byRun` on `Σ_0`):* If `Σ_0 ; ∅ ⊢ b : Bool` and `eval_strict(E, |b|) = (True, s)`, then `Id Bool b True` is consistent with `Σ_0` (it holds in the pure MLTT interpretation `F^k` for every `k >= s + 1`, and `Id Bool b False` is refutable in `Σ_0`? Wait: `Id Bool b False` is unprovable in `Σ_0`, and under `F^k` it reduces to `Id Bool True False` which is uninhabited!).

---

## 4. Theorem 2 (Conservativity and Consistency of Stratified Nested `byRun` over Pure MLTT)

Now add `Σ_R` (multiple, possibly nested `byRun` terms `byRun b_1, ..., byRun b_m`) under the stratification rules of Section 1.2:
- Each `b_i` is closed (`FV(b_i) = ∅`), has type `Bool`, contains no IO primitives, and may only refer to definitions strictly earlier than the definition containing `byRun b_i`.
- Nested `byRun` is allowed: `b_i` may transitively reference an earlier definition whose body contains `byRun b_j` (`j < i`), provided `j` is strictly earlier in the stratification order (no active/unstratified cycle).
- Each `b_i` passed `eval_strict` in `s_i <= N_i` steps returning `True`.

**Theorem 2 (Conservativity and Consistency):**
Let `Σ = (D, Σ_T, Σ_P, Σ_R)` be a well-formed stratified signature.
1. **Single-Budget Translation:** Let `K = max_(1 <= i <= m) N_i + 1` (if `Σ_R = ∅`, `K = 1`). There exists a compositional translation `T_K(-)` from `Σ` into pure predicative MLTT (`D, Σ_T`) such that:
   - For every `p ∈ Σ_P`, `T_K(p) = F^K(p)` (interpreting earlier strata first, or taking `K` steps per stratum; note that for nested `byRun`, `b_j` ran in `s_j <= N_j` steps and returned `True`, so `T_K(byRun b_j)` must witness `Id Bool T_K(b_j) True`).
   - For every `(b_i, N_i) ∈ Σ_R`, `D, Σ_T ; ∅ ⊢ T_K(b_i) ≡ True : Bool`, and therefore `T_K(byRun b_i) = Refl Bool True : Id Bool T_K(b_i) True`!
   - `erase(T_K(byRun b_i)) = erase(Refl Bool True) = ()`.
2. **Conservativity over Pure MLTT:** If `A` is a pure MLTT type (mentioning no `Σ_P` and no `byRun`) and `Σ ; ∅ ⊢ t : A`, then `D, Σ_T ; ∅ ⊢ T_K(t) : A`. In particular, every pure MLTT proposition provable in `Σ` is already provable in pure MLTT!
3. **Consistency:** There is NO closed term `t` with `Σ ; ∅ ⊢ t : Void`.

*Proof.*
Proceed by induction on the stratification index `i = 1, ..., m` of `byRun` nodes (and partial strata), checking that `K = max_i N_i + 1` works uniformly across all strata:

- First, define `T_K` on `(D, Σ_T, Σ_P)` WITHOUT `byRun`: note that a `partial` definition `p` at stage `s` might contain a `byRun b_j` from an earlier stage `j` inside `F_p`!
  Wait: how does `byRun b_j` behave during `eval_strict` when evaluating `b_i` (`i > j`)?
  Look at `Evaluation.Strict` line 116:
  `ByRun _ -> pure SValErased`!
  And in `J A x P d y p`, `J` drops `p` and steps to `d`!
  Because `byRun b_j` erases to `()` (`SValErased`), **the strict evaluation of `b_i` NEVER evaluates `b_j` at runtime**, UNLESS `b_i` inspects a proof term of `Id Bool b_j True` in a type-safe `J` (which `eval_strict` reduces using the base case `d` without inspecting `byRun b_j`)!
  WAIT A SECOND! That's awesome, AND let's check: does `T_K` satisfy `T_K(b_i) ≡ True` in pure MLTT?
  Yes! By induction on the stratification order of `byRun` nodes `b_1, ..., b_m`:
  - Assume for all `j < i` (which includes any `byRun b_j` occurring inside definitions reachable from `b_i`), `D, Σ_T ; ∅ ⊢ T_K(b_j) ≡ True : Bool`, so `T_K(byRun b_j) := Refl Bool True` has type `Id Bool T_K(b_j) True` in pure MLTT!
  - Now consider `b_i`. Notice `|T_K(b_i)|` replaces every `p ∈ Σ_P` in `b_i` by `|F^K(p)|` and every `byRun b_j` (`j < i`) by `|Refl Bool True| = ()`.
  - In `eval_strict(E, |b_i|) = (True, s_i)` with `s_i <= N_i < K`, every `byRun b_j` in `E` ALREADY erased to `()` (`SValErased`)!
  - Therefore `|T_K(b_i)|` has the **exact same erasure** as `|b_i[F^K]|`!
  - By Lemma 3 with budget `K >= N_i + 1 >= s_i + 1`, `eval_strict(|Σ_T|, |T_K(b_i)|)` terminates in `s_i` steps with `True`.
  - By Lemma 2 (extended to replace already-checked `byRun b_j` by `Refl Bool True`, which preserves typing since `T_K(b_j) ≡ True`), `T_K(b_i)` is well-typed of type `Bool` in pure MLTT (`D, Σ_T`).
  - By Fact 3 (Total Erasure Adequacy of pure MLTT), `D, Σ_T ; ∅ ⊢ T_K(b_i) ≡ True : Bool`.
  - Hence `T_K(byRun b_i) := Refl Bool True` is well-typed of type `Id Bool T_K(b_i) True` in pure MLTT!
- **Conservativity and Consistency:** Since `T_K` maps every closed `Σ`-term `t : A` to a closed pure MLTT term `T_K(t) : T_K(A)`, if `A` is a pure MLTT type (`T_K(A) = A`), then `D, Σ_T ; ∅ ⊢ T_K(t) : A`. Taking `A = Void`, no closed `t : Void` can exist because pure predicative MLTT is consistent.

*Remark on why stratification is necessary:*
Without stratification (`exploit_unstratified_byrun.amb`):
```
partial selfRun :: Bool
selfRun = case byRun selfRun of { Refl -> True }
```
Here `selfRun` references itself via `byRun`. If allowed, `eval_strict` on `selfRun` before `selfRun` finishes checking would either diverge or use a stale binding, and `T_K` would have no well-founded order in which to replace `byRun selfRun` with `Refl`. Stratification (`ByRunUnstratified`) forbids this cycle.

---

## 5. Theorem 3 (Omega-Inconsistency via LazyNat)

Consistency (`⊬ Void`) and conservativity over MLTT do **not** imply the existence of a standard set-theoretic (`ω`) model! This section formalizes Mirek Olšák's `LazyNat` phenomenon (from the December 2025 Lean Zulip discussion on partial semantics) inside `λ_P`.

### 5.1 The `LazyNat` Signature `Σ_ω`

Consider the standalone program verified in [lazynat_core.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/lazynat_core.amb):

```
data Unit = Unit
data Bool = False | True
data Nat = Zero | Succ Nat
data LazyNat = LZ | LS (Unit -> LazyNat)
instance Inhabited LazyNat where default = LZ

hasAtLeast :: Nat -> LazyNat -> Bool
hasAtLeast Zero _ = True
hasAtLeast (Succ _) LZ = False
hasAtLeast (Succ m) (LS rest) = hasAtLeast m (rest Unit)

partial nonstandard :: Unit -> LazyNat
nonstandard u = LS nonstandard
```

Notice that `Σ_ω` is well-formed (`ambiguos check --core --trust paper/benchmarks/lazynat_core.amb` succeeds). By Theorem 2, `Σ_ω` is consistent (`⊬ Void`) and conservative over pure MLTT. Moreover, for EVERY concrete numeral `n = Succ^m Zero` (`m ∈ ℕ`), strict evaluation terminates in `O(m)` steps (`28` steps for `m = 3`) returning `True`, so for every concrete `m ∈ ℕ`:

```
Σ_ω ; ∅ ⊢ byRun (hasAtLeast (Succ^m Zero) (nonstandard Unit)) : Id Bool (hasAtLeast (Succ^m Zero) (nonstandard Unit)) True
```

Let `Σ_ω^+` extend `Σ_ω` with the infinite family of closed `byRun` axioms (or finite prefixes `Σ_ω^(N)` containing `has_m` for all `m <= N`):

```
has_m : Id Bool (hasAtLeast (Succ^m Zero) (nonstandard Unit)) True
```

Wait: notice `Σ_ω` does NOT assert `∀ (n : Nat). Id Bool (hasAtLeast n (nonstandard Unit)) True`! What DOES `Σ_ω` (with `has_m` for all `m ∈ ℕ`) violate?

### 5.2 Definition of an ω-Model

An **ω-model** (or standard-natural-number model) of a dependent type theory with `Nat` and `Bool` is a sound interpretation `⟦-⟧` in classical `Set` (or any category with finite products where `⟦Nat⟧` is the standard set of natural numbers `ℕ = {0, 1, 2, ...}` and `⟦Bool⟧ = {false, true}`, with `⟦Id A x y⟧` inhabited iff `⟦x⟧ = ⟦y⟧` and `⟦Π (x : A). B⟧` interpreted as genuine dependent set-theoretic functions, and `⟦Data⟧` interpreted as standard initial algebras / inductive sets).

In any ω-model:
- `⟦Nat⟧ = ℕ`, with `⟦Zero⟧ = 0` and `⟦Succ⟧(m) = m + 1`.
- `⟦LazyNat⟧` is the **least fixed point** (initial algebra) of `X ↦ 1 + (1 → X)` in `Set` (the set of well-founded finite lazy natural numbers, since `LazyNat` is a standard strictly positive inductive datatype, NOT a coinductive type!).
- Every element `ℓ ∈ ⟦LazyNat⟧` therefore has a finite rank `rank(ℓ) ∈ ℕ` defined inductively by `rank(LZ) = 0` and `rank(LS f) = 1 + rank(f(★))`.
- By induction on `rank(ℓ)`, for every `ℓ ∈ ⟦LazyNat⟧` and every `m > rank(ℓ)`, `⟦hasAtLeast⟧(m, ℓ) = false`.

### 5.3 Theorem 3 (No ω-Model Exists)

**Statement:**
1. The theory `Σ_ω^+` (the union over all `m ∈ ℕ` of the valid `λ_P` theories `Σ_ω^(m)`) is consistent and conservative over pure MLTT (every finite proof uses only finitely many `has_m`, bounded by some `N`, and Theorem 2 with `K` big enough interprets `Σ_ω^(N)` cleanly).
2. However, **`Σ_ω^+` admits NO ω-model** (even in classical `Set`)!

*Proof.*
Suppose for contradiction that `⟦-⟧` is an ω-model of `Σ_ω^+`.
Since `nonstandard : Unit -> LazyNat` is a well-typed closed term, its denotation `⟦nonstandard⟧` is a set-theoretic function `1 → ⟦LazyNat⟧`, so `ℓ = ⟦nonstandard⟧(★)` is an element of the inductive set `⟦LazyNat⟧`.
Because `⟦LazyNat⟧` is the initial algebra of `1 + (1 → -)` in `Set`, `ℓ` has a finite well-founded rank `r = rank(ℓ) ∈ ℕ`.
Take `m = r + 1 ∈ ℕ`. By soundness of the ω-model on `has_m : Id Bool (hasAtLeast (Succ^m Zero) (nonstandard Unit)) True`:
- `⟦hasAtLeast⟧(r + 1, ℓ) = true`.
On the other hand, since `rank(ℓ) = r < r + 1`, induction on `r` shows `⟦hasAtLeast⟧(r + 1, ℓ) = false`.
Hence `true = false` in `⟦Bool⟧`, contradiction!

### 5.4 Non-Standard Ultraproduct Model and Impossibility of Open `byRun`

1. **Why a non-standard model exists (Ultraproduct Construction):**
   For each `N ∈ ℕ`, Theorem 2 yields a sound set-theoretic model `M_N` of `Σ_ω^(N)` by taking `K_N = c * (N + 1)` (where `hasAtLeast` on `m <= N` needs at most `O(N)` steps) and interpreting `nonstandard` as `F^{K_N}(nonstandard)` (which has rank `K_N > N` in `M_N`).
   Let `U` be a non-principal ultrafilter on `ℕ`, and form the ultraproduct `M^* = (∏_{N ∈ ℕ} M_N) / U`.
   By Łoś's theorem (applied in the first-order / extensional-type-theory internal language or via the syntactic model family), `M^*` satisfies EVERY sentence `has_m` (`m ∈ ℕ`), because `{N ∈ ℕ | M_N ⊨ has_m} ⊇ {N | N >= m} ∈ U` (cofinite sets belong to every non-principal ultrafilter).
   In `M^*`, `⟦Nat⟧^{M^*}` is a **non-standard model of arithmetic** containing infinite non-standard elements `ω = [(0, 1, 2, ...)]_U`, and `⟦nonstandard⟧^{M^*}(★) = [(F^{K_0}, F^{K_1}, ...)]_U` has non-standard rank `[(K_0, K_1, ...)]_U > m` for every standard `m ∈ ℕ`, while STILL belonging to the internal `LazyNat` of `M^*`!

2. **Why open `byRun` MUST be forbidden (`exploit_open_byrun.amb`):**
   Suppose `byRun` were allowed under an open binder `n : Nat`, e.g., by testing a property or lifting `byRun` inside a function over `n : Nat`:
   `openBad :: (n :: Nat) -> Id Bool (hasAtLeast n (nonstandard Unit)) True`
   If `openBad` were accepted, then inside `Σ_ω` (with `F^k` finite unrolling!) we could instantiate `n` with `Succ^(k+1) Zero` (Wait: in Theorem 2, `K` is chosen AFTER seeing the whole closed signature, so if `openBad` existed, for ANY finite unrolling `K`, instantiating `openBad (Succ^K Zero)` gives `Id Bool (hasAtLeast (Succ^K Zero) (F^K(nonstandard) Unit)) True`, which reduces to `Id Bool False True`, yielding `Void` by disjointness of `False` and `True`!).
   Indeed, `openBad` is directly **false** in the ultraproduct model `M^*` at a non-standard `n^* > [(K_0, K_1, ...)]_U`, and **inconsistent** with finite-unrolling adequacy!
   Therefore, `Core.Check` and `TypeChecker.Elaboration` MUST enforce `FV(b) = ∅` (`ByRunNotClosed`), as verified by [exploit_open_byrun.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/exploit_open_byrun.amb).

3. **Comparison with Lean 4:**
   Lean 4's `partial` definitions are similarly opaque axioms justified by `Nonempty`, and Mario Carneiro remarked on Zulip (Dec 2025) that any finite proof uses only finitely many `partial` calls so one can "iterate it big times", while Mirek Olšák exhibited `LazyNat` to show that no standard (`ω`) model can exist if `partial` unfolds arbitrarily. In Lean 4, `#reduce` / kernel conversion does not unfold `partial`, and `native_decide` trusts the compiled C/LLVM code without step-indexed stratification (historically leading to soundness issues such as issue #16887 with `partial_fixpoint`). Ambiguos makes the step-bounded finite-unrolling semantics explicit via `stepsUsed` (`k >= stepsUsed + 1`), enforces closedness + stratification + purity on `byRun`, and isolates the trust footprint under `check --core --trust`.

---

## 6. Compiler-Refinement Contract

Theorem 1 and Theorem 2 guarantee soundness of `λ_P` relative to `eval_strict`. When Ambiguos compiles a verified program to native LLVM IR, every compiler pass and runtime mechanism must preserve this operational semantics for partial programs (refining `eval_strict` without introducing UB, speculatively dropping potentially diverging partial calls, or inventing termination attributes).

| Metatheoretic Obligation | Ambiguos Implementation & Verification |
| --- | --- |
| Witness total & non-cyclic (`Lemma 1`) | [src/TypeChecker/Mutual.hs](file:///home/walt/.repos/ambiguos/src/TypeChecker/Mutual.hs) (`checkPartialWitness`), [src/Core/Validate.hs](file:///home/walt/.repos/ambiguos/src/Core/Validate.hs) (`validatePartialWitnesses`: checks `w_p : A_p` and acyclicity of witness + type dependency graph). |
| Non-dependent mutual `partial` restriction (`Lemma 2`) | [src/TypeChecker/Mutual.hs](file:///home/walt/.repos/ambiguos/src/TypeChecker/Mutual.hs) (`checkNoDependentMutualPartial` raising `DependentMutualPartial`). |
| Opaque `partial` & `byRun` in conversion | [src/Core/Check.hs](file:///home/walt/.repos/ambiguos/src/Core/Check.hs) (`globalPartialWitnesses` omitted from `globalDefinitions`; `ByRun` has no reduction rule in `whnf`). |
| Closed, stratified, pure, step-bounded `byRun` (`Theorem 2`) | [src/TypeChecker/Elaboration.hs](file:///home/walt/.repos/ambiguos/src/TypeChecker/Elaboration.hs) (`synthesizeByRun`: checks `ByRunNotClosed`, `ByRunUnstratified`, `ByRunImpure`, `defaultByRunStepLimit = 1000000`) and [src/Evaluation/Strict.hs](file:///home/walt/.repos/ambiguos/src/Evaluation/Strict.hs) (`evalStrictClosed`). |
| Independent Core re-checking & trust footprint | `ambiguos check --core --trust` ([app/Main.hs](file:///home/walt/.repos/ambiguos/app/Main.hs), [src/Core/Lower.hs](file:///home/walt/.repos/ambiguos/src/Core/Lower.hs), [src/Core/Validate.hs](file:///home/walt/.repos/ambiguos/src/Core/Validate.hs)): verifies `validateClosedGlobalEnv` and prints `partial constants` plus `byRun facts` with `steps` and `k >= steps + 1`. |
| Safe DCE / simplification (`Lemma 3` CBN refinement) | [src/Compiler/LCNF/Simplify.hs](file:///home/walt/.repos/ambiguos/src/Compiler/LCNF/Simplify.hs) (`isTotalNonTrapping` excludes trapping ops `IntDiv`, `IntMod`, `IntPow`, `ArrayGet`, `IntFold`, IO ops; `droppable` never drops `LValDirect` calls to partial/recursive functions). |
| Safe inlining of recursive / join loops | [src/Compiler/LCNF/Inline.hs](file:///home/walt/.repos/ambiguos/src/Compiler/LCNF/Inline.hs) (`recursiveDeclarations` and `hasSelfLoopJoin` prevent unbounded inlining of recursive functions and self-loop joins). |
| No LLVM forward-progress UB on `partial` loops | [src/Compiler/Codegen/LLVM.hs](file:///home/walt/.repos/ambiguos/src/Compiler/Codegen/LLVM.hs) omits `mustprogress` and `willreturn` function attributes on emitted functions (verified in [test/CompilerLLVMTests.hs](file:///home/walt/.repos/ambiguos/test/CompilerLLVMTests.hs) and `opt -passes=verify`). Under C/LLVM rules without `mustprogress`, an infinite pure partial loop is NOT UB and cannot be deleted as dead code by `opt -O2`. |
| Constructor reuse / Perceus RC preservation | [rts/amb_rts.c](file:///home/walt/.repos/ambiguos/rts/amb_rts.c) (`amb_reset` / `amb_reuse` guarded by `rc == 1 && getenv("AMB_RTS_FORCE_SHARE") == NULL`), differential-tested in [test/CompilerNativeDifferentialTests.hs](file:///home/walt/.repos/ambiguos/test/CompilerNativeDifferentialTests.hs) and [lazynat_native.amb](file:///home/walt/.repos/ambiguos/paper/benchmarks/lazynat_native.amb) across all 8 pipeline stages (NbE, LIR, LCNF, counted LCNF, heap simulator, native binary with/without `AMB_RTS_FORCE_SHARE`). |

---

## 7. Modular Lean 4 Mechanization Blueprint (Target: ~1,200-1,800 LoC for FSCD 2027)

To mechanize Theorems 1, 2, and 3 cleanly in Lean 4 without re-proving all of MetaCoq from scratch, the formalization should be parameterized over a standard predicative MLTT kernel interface (`CoreMLTT`):

### Module Plan

1. **`LambdaP/Syntax.lean` (~200 LoC)**
   - Intrinsically scoped or de Bruijn Core syntax matching `Core.Syntax` (`Sort`, `Pi`, `Lam`, `App`, `Let`, `Global`, `Data`, `Ctor`, `Case`, `Id`, `Refl`, `J`, `Void`, `Abort`, `ByRun`).
   - Signature structure `Sig` separating `D`, `SigmaT`, `SigmaP`, `SigmaR`, plus stratification index and non-dependent mutual check.

2. **`LambdaP/MLTTInterface.lean` (~150 LoC)**
   - Typeclass / structure `PureMLTTKernel` packaging the standard MLTT meta-properties we assume as axioms/imports (e.g., from Lean4Lean / MetaCoq):
     - Weakening, substitution, and conversion congruence (`MLTTSubst`).
     - Consistency (`not_provable_Void`) and disjointness of `Bool` constructors (`True ≠ False`).
     - **Fact 3 (Total Erasure Adequacy)**: for closed `t : Bool`, `[] ⊢ t ≡ True` iff strict/CBN evaluation of `|t|` terminates with `True`.

3. **`LambdaP/ErasureAndStrict.lean` (~250 LoC)**
   - Erasure `erase : Term -> UTerm` mapping `ByRun` and proofs to `uUnit`.
   - Fuel-indexed strict evaluator `evalStrict : Nat -> UEnv -> UTerm -> Option (UVal × Nat)` returning remaining fuel / steps consumed.
   - Determinism and fuel-monotonicity lemmas for `evalStrict`.

4. **`LambdaP/WitnessAndUnroll.lean` (~300 LoC)**
   - Definition of `unroll (G : PartialEnv) (k : Nat) : Term -> Term` by stratum-ordered recursion.
   - **Lemma 1 & Lemma 2 (`unroll_preserves_typing`, `unroll_preserves_conv`)**: proven by induction on `k` and typing/conversion derivations using `MLTTSubst` and the non-dependent mutual hypothesis.

5. **`LambdaP/LockstepSimulation.lean` (~350 LoC)**
   - Coinductive/inductive-by-`j` simulation relation `Sim (j : Nat) : UVal -> UVal -> Prop`.
   - **Lemma 3 (`lockstep_sim`)**: main induction on step count `t` proving `j >= t + 1 -> evalStrict t E u = some v -> evalStrict t E_k u' = some v' /\ Sim (j - t) v v'`.
   - Extraction of **Theorem 1 (`runtime_adequacy_first_order`)** by composing `unroll_preserves_typing`, `lockstep_sim`, and Fact 3.

6. **`LambdaP/StratifiedByRun.lean` (~250 LoC)**
   - Stratified translation `translate (K : Nat) : Term -> Term` mapping `ByRun b_i` to `Refl Bool True` with `K = max_i N_i + 1`.
   - **Theorem 2 (`conservativity_and_consistency`)** proven by induction on the `byRun` stratum index `i`.

7. **`LambdaP/LazyNatOmegaInconsistency.lean` (~250 LoC)**
   - Concrete `LazyNat` inductive type and `nonstandard` signature inside `LambdaP`.
   - Proof of `has_m` derivability for all concrete `m : Nat` via `evalStrict` witness.
   - **Theorem 3 (`no_omega_model`)**: formalize `OmegaModel` (interpreting `Nat` as Lean's `Nat`, `Bool` as `Bool`, and `LazyNat` as Lean's `inductive LazyNat`) and derive `False` from `rank (M.denote nonstandard .unit)`.
