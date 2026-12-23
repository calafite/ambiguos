# Revision history for ambiguos

## [Unreleased]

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
