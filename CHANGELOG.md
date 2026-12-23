# Revision history for ambiguos

## [Unreleased]

- Add an explicit impredicative proposition sort to the trusted Core with a syntactic subsingleton elimination guard and no cumulativity with Type universes.
- Add surface `Prop` syntax, pretty-printing, and source declarations in the proposition universe; lower these declarations into the independently checked Core environment.
- Reject top-level declarations that reuse an existing binding identity, including names hidden by imports. Local lexical shadowing remains allowed.
- Merge repeated imports only when their bindings have the same canonical module origin and declaration identity. Keep same-named qualified term bindings from distinct modules independent.
- Align dependent literal-branch refinement with runtime matching and Core convertibility, including exact float bits, NaN no-match behavior, reducible string constructors, and default-only case reduction.

## 0.1.0.0 -- YYYY-mm-dd

* First version. Released on an unsuspecting world.
