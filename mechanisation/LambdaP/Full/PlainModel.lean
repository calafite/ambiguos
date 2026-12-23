/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PlainFamilies

/-!
# the fundamental lemma for plain signatures

every family of the signature is plain, atomic tables are over literals and plain families.
the tree condition holds, so the fundamental lemma needs no hypothesis. consistency, disjoint
constructors and the form of closed members follow from interpretation.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime}

/-- **the fundamental lemma for plain signatures**: every judgement of an ordered signature
whose families are all plain is interpreted. -/
theorem Ordered.plainModel (sig : Ordered S) (plain : ∀ f F, S.families f = some F → F.Plain)
    (R : Runtime) : Interprets S S R :=
  sig.interprets fun {_ _ _} prev ext ih _ check =>
    check.readPlain prev ext ih fun _ _ found => plain _ _ (ext.families found)

/-- consistency of every ordered signature whose families are all plain. -/
theorem Ordered.plain_consistent (sig : Ordered S)
    (plain : ∀ f F, S.families f = some F → F.Plain) (R : Runtime) {b : Tm}
    (d : Typed S b .void) : False :=
  Interprets.consistent (sig.plainModel plain R) d

end LambdaP.Full
