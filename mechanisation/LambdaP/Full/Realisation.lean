/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealTables

/-!
# realisation and the pure theorem for plain programs
-/

namespace LambdaP.Full

variable {P Q : Program} {R : Runtime}

/-- every previously declared name realises its kernel body in the final
runtime. a block uses only the induction hypothesis for its strict prefix. -/
theorem Pure.globals (pure : Pure Q) (world : RealWorld P R) (runs : P.Runs R)
    (ext : Extends Q.sig P.sig) (matchR : Q.Matches R) : Globals Q.sig P.sig R := by
  induction pure with
  | empty => intro _ _ _ g; cases g
  | family _ fresh _ ih => exact ih ((Extends.family _ fresh).trans ext) matchR
  | operation _ fresh _ ih => exact ih ((Extends.operation _ fresh).trans ext) matchR
  | higher _ fresh _ _ _ _ ih => exact ih ((Extends.higher _ fresh).trans ext) matchR
  | @define Q g A b e _ fresh check _ er ih =>
    have inc := Extends.define A b fresh
    have old : Q.Matches R := by
      intro k d found
      have ne : k ≠ g := by rintro rfl; rw [fresh] at found; cases found
      have out := matchR (inc.definitions found)
      simpa only [insertAt, ite_eq_right ne] using out
    have earlier := inc.trans ext
    have names : Globals Q.sig P.sig R := ih earlier old
    intro k T t found env
    by_cases eq : k = g
    · subst k
      have body := matchR found
      simp only [Signature.define, insertAt, ↓reduceIte] at found body
      cases found
      have term : RealTerm Q.sig P.sig R [] b A :=
        (check.2.2.2.erased world runs earlier names (world.recursors runs earlier)
          (world.splits runs earlier)).1
      intro _ _ _ ev
      cases ev with
      | glob defn run =>
        rw [body] at defn
        cases defn
        exact term.closed er _ _ _ run
    · simp only [Signature.define, insertAt, ite_eq_right eq] at found
      exact names found env
  | @block Q B F types _ check ih =>
    have earlier := (Extends.block check).trans ext
    have old : Q.Matches R := by
      intro k d found
      have both := check.old found
      exact (matchR both.1).trans both.2
    have names : Globals Q.sig P.sig R := ih earlier old
    intro g T t found env
    by_cases new : ∃ j M, F.members[j]? = some M ∧ g = B.first + j
    · obtain ⟨j, M, mem, rfl⟩ := new
      rw [(Q.block_new B types mem).1] at found
      cases found
      exact (matchR.loaded check).member world runs earlier names check.1 mem
        (check.2 j M mem).2.1.2.2.2 env
    · have prior := Q.block_old (B := B) (F := F) (g := g) types
        (fun j M mem eq => new ⟨j, M, mem, eq⟩)
      rw [prior.1] at found
      exact names found env

/-- every higher-order primitive of a pure program is a definition, whose code abstracts the
retained arguments. -/
theorem Pure.higherCode (pure : Pure P) {g : Nat} {ks : List Bool}
    (found : P.sig.operations g = some ks) :
    (∃ d, P.sig.definitions g = some d) ∧
      ∃ e, P.bodies g = some (abstractions (ks.count true) e) := by
  induction pure with
  | empty => cases found
  | family _ _ _ ih => exact ih found
  | operation _ _ _ ih => exact ih found
  | @define Q h A b e _ fresh _ _ _ ih =>
    obtain ⟨⟨d, here⟩, code⟩ := ih found
    have ne : g ≠ h := by rintro rfl; rw [fresh] at here; cases here
    refine ⟨⟨d, insertAt_old (A, b) fresh here⟩, ?_⟩
    simpa only [insertAt, ite_eq_right ne] using code
  | @block Q B F types _ check ih =>
    rw [Program.block_operations] at found
    obtain ⟨⟨d, here⟩, code⟩ := ih found
    obtain ⟨now, body⟩ := check.old here
    exact ⟨⟨d, now⟩, by rwa [body]⟩
  | @higher Q h js A b e _ _ here binders bodies code ih =>
    simp only [Signature.callable, insertAt] at found
    split at found
    · subst g
      cases found
      obtain ⟨c, rfl⟩ := erase_binders binders code
      exact ⟨⟨_, here⟩, c, bodies⟩
    · exact ih found

/-- the higher-order primitives of a pure program can be called. -/
theorem Pure.callable (pure : Pure P) : P.Callable := fun _ _ found => (pure.higherCode found).2

/-- **realisation of erasure** for a pure program with a world of direct families and a reading
of its tables: a successful evaluation of a closed erased term realises that term at its chosen
meaning. -/
theorem Pure.realisation_of_world (pure : Pure P) (world : RealWorld P R) : Realisation P R :=
  world.closed
    (fun runs => pure.globals world runs (.refl _) (fun {g _} _ => runs.definitions g))
    (fun runs => world.toModelWorld.recursors runs (.refl _))
    (fun runs => world.toModelWorld.splits runs (.refl _))

/-- **realisation of erasure for plain programs.** a successful evaluation
of a closed erased term realises that term at its chosen meaning. -/
theorem Pure.realisation (pure : Pure P)
    (plain : ∀ f F, P.sig.families f = some F → F.Plain) (R : Runtime) :
    Realisation P R :=
  pure.realisation_of_world
    ⟨(⟨pure.ordered, plain⟩ : PlainWorld P.sig R).toModelWorld,
      fun runs => PlainWorld.reads ⟨pure.ordered, plain⟩ runs, pure.callable⟩

/-- **the pure theorem for plain programs.** consistency, disjointness,
canonicity and adequacy of erasure, including structural definitions. -/
theorem Pure.plain_pure (pure : Pure P)
    (plain : ∀ f F, P.sig.families f = some F → F.Plain) (R : Runtime) :
    PureTheorem P R :=
  pure.ordered.plain_pure plain R (pure.realisation plain R)

end LambdaP.Full
