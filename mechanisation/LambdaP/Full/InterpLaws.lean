/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.DataLaws

/-!
# every interpreted type is lawful

one induction over the interpretation gives symmetry, transitivity, typed head
expansion and invariance of realisers for each semantic type.
-/

namespace LambdaP.Full

variable {Sg : Signature} {run : Runtime}

/-- **the semantic type of an interpreted type is a partial equivalence, closed
under typed head expansion, with realisers invariant under it.** -/
theorem Interp.per {m A S} (h : Interp Sg run (universeSem Sg run) m A S) : Per Sg A S := by
  induction h with
  | sort r => exact (universe_per _).convert (.symm r.2.2)
  | void r => exact void_per.convert (.symm r.2.2)
  | litTy r => exact lit_per.convert (.symm r.2.2)
  | id r _ _ _ _ => exact id_per.convert (.symm r.2.2)
  | @pi A k B C m n SB F r domain left right equal ihB ihF _ =>
      refine Per.convert (pi_per ihB ihF (fun a b e => ?_) equal) (.symm r.2.2)
      exact (right a b e).unique (left b b ((ihB.left (ihB.flip e))))
  | @data A f F j M p ix e e' Φ level r family member indices bound types moved convert children
      ih _ =>
      have coherent : Coherent Sg Φ F (p.spineSub blank) := by
        refine ⟨fun Γ t c c' s s' d tele => ih Γ t c c' s s' d tele,
          fun Γ t c c' s s' d tele => ⟨_, convert Γ t c c' s s' d tele⟩, ?_⟩
        intro Γ t c c' s s' d u u' d' one two
        exact (types Γ t c' d u u' d' two).unique (moved Γ t c c' s s' d' one)
      exact (data_per ⟨coherent, children⟩ j ix).convert (.symm r.2.2)

end LambdaP.Full
