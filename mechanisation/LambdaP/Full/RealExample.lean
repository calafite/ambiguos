/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Realisation
import LambdaP.Full.Computation

/-!
# adequacy for the recursive test at one
-/

namespace LambdaP.Full

/-- decoding a successful run in a plain pure program needs no additional
hypothesis on the runtime or the observation type. -/
theorem Pure.plain_quote {P : Program} (pure : Pure P)
    (plain : ∀ f F, P.sig.families f = some F → F.Plain) {R : Runtime}
    (runs : P.Runs R) {A u v e steps unfoldings}
    (obs : Observation P.sig A) (ty : Typed P.sig u A) (erasable : Erasable P.sig u)
    (he : erase P.sig u = some e) (ev : Eval R .nil e steps unfoldings v) :
    Equal P.sig u (quoteVal false v) A :=
  pure.ordered.plain_adequate_quote plain R (pure.realisation plain R) runs obs ty erasable he ev

namespace Computation

/-- the only family used by this program is the plain family of naturals. -/
theorem plain : ∀ f F, program.sig.families f = some F → F.Plain := by
  intro f F found
  change insertAt Signature.empty.families 0 naturals f = some F at found
  unfold insertAt at found
  split at found
  · cases found
    simp [Family.Plain, naturals, Arg.Plain]
  · cases found

/-- the recursive program meets both conclusions of the pure theorem. -/
theorem sound : PureTheorem program machine := pure_program.plain_pure plain machine

/-- the six step execution of the recursive definition yields a typed
kernel equality at the literal type. -/
theorem seven : Equal program.sig (.app true (.const 0) (successor z)) (.lit 7) .litTy := by
  have ext : Extends S program.sig := Extends.block (P := ⟨S, fun _ => none⟩) block_checked
  obtain ⟨ca, cb, ⟨i, ty⟩, body⟩ := (block_checked.2 0 _ rfl).2.1
  have fn : Typed program.sig (.const 0) (.pi true D .litTy) :=
    .const (body := block.kernel 0 _) rfl ca cb (ty.extend ext) (body.extend ext)
  have app : Typed program.sig (.app true (.const 0) (successor z)) .litTy :=
    .app fn ((succ (zero [])).extend ext)
  exact pure_program.plain_quote plain runs
    ⟨⟨0, .litTy⟩, FirstOrderWith.literal _ _ _⟩ app
    (by simp [Erasable]) rfl execution

end Computation
end LambdaP.Full
