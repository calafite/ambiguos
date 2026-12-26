/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Elimination
import LambdaP.Full.Fundamental

/-!
# the fundamental lemma, with the tree condition as the one hypothesis

every family obligation of the induction is discharged by the elimination
theorem. what remains is the condition on trees for atomic tables, which is
proved for signatures without families.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime}

/-- **the fundamental lemma**: every ordered signature interprets all its
judgements, given the tree condition for its atomic tables. -/
theorem Ordered.interprets (sig : Ordered S)
    (trees : ∀ {V o p}, Ordered V → Extends V S → Interprets V S R →
      S.primitives o = some p → p.Checked V → p.Reads V S R) :
    Interprets S S R :=
  Operations.interprets
    (sig.operations sig (.refl S)
      (fun {_ _ _} _ ext ih found check => check.model sig ext ih found) trees)
    sig (.refl S)

/-- consistency of every ordered signature, given the tree condition. -/
theorem Ordered.consistent (sig : Ordered S) {b : Tm}
    (trees : ∀ {V o p}, Ordered V → Extends V S → Interprets V S R →
      S.primitives o = some p → p.Checked V → p.Reads V S R) (d : Typed S b .void) :
    False :=
  Interprets.consistent (sig.interprets trees) d

end LambdaP.Full
