/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.MethodResult

/-!
# elimination for families without recursive fields

the method is applied to the related fields, and there are no recursion
hypotheses to supply.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j l c : Nat} {M : Member} {C : Ctor}
  {p ms hs q mt ht ix iy s t a b w w' : Tm}

/-- the entries of a constructor are one per field. -/
theorem entries_length (f n : Nat) (args : List Arg) (o : Nat) :
    (entries f n o args).length = args.length := by
  induction args generalizing o with
  | nil => rfl
  | cons a rest ih => simp only [entries, List.length_cons, ih]

/-- the part of a method type after its field binders. -/
def methodInner (f : Nat) (F : Family) (j c : Nat) (C : Ctor) : Tm :=
  pis (hypothesisBinders F.members.length C.args.length 0 (recursives [] 0 C.args))
    (.app true
      (LambdaP.Full.apps (.var ((recursives [] 0 C.args).length + C.args.length +
        (F.members.length - 1 - j))) []
        (C.result.rename fun i => skip (flagsOf C.args) F.members.length i +
          (recursives [] 0 C.args).length))
      (.con f j c (varSpine F.params.length ((recursives [] 0 C.args).length + C.args.length +
        F.members.length)) (varSpine C.args.length (recursives [] 0 C.args).length)))

/-- a method type is its field binders followed by its inner part. -/
theorem methodType_eq (f : Nat) (F : Family) (j c : Nat) (C : Ctor) :
    methodType f F j c C = methodAfter f F [] C.args (methodInner f F j c C) := rfl

/-- every constructor of the family has only ordinary fields. -/
def Flat (F : Family) : Prop :=
  ∀ M ∈ F.members, ∀ C ∈ M.ctors, recursives [] 0 C.args = []

/-- without recursive fields the reduct is the method on the fields. -/
theorem elimReduct_flat (none : recursives [] 0 C.args = []) :
    elimReduct f F C p ms hs a w = LambdaP.Full.apps w (C.args.map Arg.kept) a := by
  unfold elimReduct
  rw [none]
  rfl

/-- **elimination for families without recursive fields.** -/
theorem Presentation.flat (d : Presentation S R f F) (sig : Ordered S) (flat : Flat F) :
    Eliminates S R f F := by
  intro j M l p ms hs q mt ht ix iy s t mem h inds major
  have ty := d.meaning mem h.params.self inds.self
  have rel := (major.atMeaning ty).2.2.2
  change DataRel S (meaningOf S R) f F p (.value j ix s t) at rel
  cases rel with
  | @value _ _ _ _ c C N u a v b mem' ctor ep _ one two args result _ =>
    rw [mem] at mem'
    cases mem'
    have inM := List.mem_of_getElem? mem
    have inC := List.mem_of_getElem? ctor
    have none := flat M inM C inC
    obtain ⟨w, w', get, get', method⟩ := h.methods.method mem ctor
    have msp := h.motives.first.1.isSpine
    have mlen : ms.length = F.members.length := by
      have size := h.motives.first.1.fields_length
      rwa [motive_length] at size
    have fn : Related S R ((methodAfter f F [] C.args (methodInner f F j c C)).subst
        (ms.spineSub (p.spineSub blank))) w w' := method
    have out := d.walk sig h.params.self C.args ⟨M, inM, C, inC, (List.nil_append _).symm⟩
      (d.locals h.params.self) (Agrees.start msp mlen _) fn args
    have asp := out.1.first.1.isSpine
    have alen : a.length = C.args.length := by
      rw [out.1.first.1.fields_length, entries_length]
    have agrees := Agrees.fields (S := S) (R := R) (f := f) C.args (before := [])
      (Agrees.start msp mlen (p.spineSub blank)) out.1
    have shape := (d.check.resultShape inM inC)
    have inner : methodInner f F j c C = (Tm.app true
      (LambdaP.Full.apps (.var ((recursives [] 0 C.args).length + C.args.length +
        (F.members.length - 1 - j))) []
        (C.result.rename fun i => skip (flagsOf C.args) F.members.length i +
          (recursives [] 0 C.args).length))
      (.con f j c (varSpine F.params.length ((recursives [] 0 C.args).length + C.args.length +
        F.members.length)) (varSpine C.args.length (recursives [] 0 C.args).length))) := by
      unfold methodInner
      rw [none]
      rfl
    obtain ⟨m, _, slot, _⟩ := h.motives.motive mem
    have body := methodBody_inst (f := f) (c := c) (F := F) (C := C) (p := p) (a := a)
      (hsp := .nil) (m := m) shape.1 shape.2 h.params.first.1.bound_length
      h.params.first.1.isSpine msp mlen asp alen trivial (by rw [none]; rfl) slot agrees
    have res : (methodInner f F j c C).subst (a.spineSub (ms.spineSub (p.spineSub blank))) =
        resultAt ms j (resultIndices f F C p a) (.con f j c p a) := by
      rw [inner]; exact body
    have method' : Related S R (resultAt ms j (resultIndices f F C p a) (.con f j c p a))
        (elimReduct f F C p ms hs a w) (elimReduct f F C q mt ht b w') := by
      rw [elimReduct_flat none, elimReduct_flat none, ← res]
      exact out.2
    exact h.iota d sig mem ctor inds major.checked.equal ep one two out.1.self result get get'
      method'

end LambdaP.Full
