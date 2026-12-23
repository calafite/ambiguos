# Revision history for ambiguos

## [Unreleased]

- Add definitional proof irrelevance (conversion half). Two proofs of one proposition are now definitionally equal in the elaborator's unifier and, independently, in `Core.Check`: the core infers the type of the first term itself, requires its inferred sort to be `Prop`, and requires the second term's type to be convertible with it, so a member of `data Wrap :: Choice -> Type` over `LeftChoice` checks at `Wrap RightChoice`. It never applies to data in a `Type`, to a proposition itself, to proofs of different propositions, or to a term whose type cannot be read (the check then compares as before). `Core.Check.convertibleIn` takes the types of the free variables; `convertible` keeps its closed-term meaning. Runtime erasure of proofs is not part of this change.
- Stop treating distinct constructors of a proposition as a proof that an index match is impossible. With irrelevance the proofs are equal, so an empty match over `Wrap RightChoice`, or a `Twice m m` index that contains itself under a proof constructor, is now reported as a non-exhaustive match instead of being accepted as absurd.
- Reject a proposition passed for a `Type` argument (`Just p`, `[p]`, `idf p` with `p :: P` and `P :: Prop`) in the elaborator, with `Expected: Type  |  Actual: Prop`, so the Core gate is a second line of defence rather than the only check. Metas the elaborator invents for unannotated binders and results may still stand for proofs.
- Swap fixed: universe mismatches printed `Expected` and `Actual` the wrong way round.
- Verify the real bodies of `partial` definitions in the Core (`check --core`, the gate, `Core.Validate`), not only their inhabitation witnesses. A body is type checked but never unfolded, so non-terminating partial recursion stays accepted.
- Gate every REPL expression that mentions `Prop`, not only those that contain a `case`; `[p]` and `Just p` no longer evaluate when the same term is rejected as a declaration.
- Reject an unapplied type family used as a type (`g :: List -> Nat`, `h :: Ev -> Nat` with `Ev :: Nat -> Prop`) with `Expected a Type universe`.
- Unfold the definitions a datatype declaration depends on when checking a `case` mid-elaboration, so `data T :: P` with `P = Prop` is accepted or rejected with the readable elimination diagnostic instead of a raw Core error.
- Verify every module, REPL declaration, and REPL expression that mentions `Prop` with the independent Core (`Core.Gate`), and treat a lowering failure as an error. The REPL previously accepted eliminations of multi-constructor propositions into `Type` written as `where` clauses or applied lambdas.
- Report eliminations of propositions inside `where` clauses, local functions, and lambdas without signatures with the readable elaborator diagnostic, by checking the scrutinee type after the branches are solved.
- Reject `Prop` where `Type` is expected in the elaborator subtype check, in agreement with the Core (no cumulativity between `Prop` and `Type`).
- Document the proposition trust gate, `check --core`, and the large elimination rule in the README.
- Add an explicit impredicative proposition sort to the trusted Core with a syntactic subsingleton elimination guard and no cumulativity with Type universes.
- Add surface `Prop` syntax, pretty-printing, and source declarations in the proposition universe; lower these declarations into the independently checked Core environment.
- Reject top-level declarations that reuse an existing binding identity, including names hidden by imports. Local lexical shadowing remains allowed.
- Merge repeated imports only when their bindings have the same canonical module origin and declaration identity. Keep same-named qualified term bindings from distinct modules independent.
- Align dependent literal-branch refinement with runtime matching and Core convertibility, including exact float bits, NaN no-match behavior, reducible string constructors, and default-only case reduction.

## 0.1.0.0 -- YYYY-mm-dd

* First version. Released on an unsuspecting world.
