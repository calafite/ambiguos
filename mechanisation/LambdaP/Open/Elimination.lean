/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Recursion

/-!
# elimination for inductive families

by induction on the relation of the scrutinees. a value is related by a common
constructor with related fields; the method is applied to the fields and to the
recursion hypotheses, and the hypotheses are the eliminator at the children,
which the induction supplies.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {F : Family} {f j lv : Nat} {M : Member} {C : Ctor}
  {p ms hs q mt ht : Tm}

/-- what the induction proves for each mode of the relation. -/
def Claim (S : Place) (f : Nat) (F : Family) (p ms hs q mt ht : Tm) :
    DataMode → Prop
  | .value j ix s t => ElimAt S f F p ms hs q mt ht j ix s t
  | .fields args l _ a c => Ready S f F p ms hs q mt ht args l a c

/-- **the reducts of two related nodes are related** at the result of the motive, given the
eliminator statement at every recursive field. -/
theorem Presentation.reducts (d : Presentation S f F) (sig : Ground S)
    (h : CasesAt S f F lv p ms hs q mt ht) {c : Nat} {a₁ a₂ : Tm} (member : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C)
    (rel : DataRel S (meaningOf S) f F p
      (.fields C.args (p.spineSub blank) (p.spineSub blank) a₁ a₂))
    (ready : Ready S f F p ms hs q mt ht C.args (p.spineSub blank) a₁ a₂) :
    ∃ w w', hs.get (F.methodIndex j c) = some w ∧ ht.get (F.methodIndex j c) = some w' ∧
      SpineAt S (entries f F.params.length 0 C.args) (p.spineSub blank) a₁ a₁ a₁ ∧
      Related S (resultAt ms j (resultIndices f F C p a₁) (.con f j c p a₁))
        (elimReduct f F C p ms hs a₁ w) (elimReduct f F C q mt ht a₂ w') := by
  have inM := List.mem_of_getElem? member
  have inC := List.mem_of_getElem? ctor
  obtain ⟨w, w', get, get', method⟩ := h.methods.method member ctor
  have msp := h.motives.first.1.isSpine
  have mlen : ms.length = F.members.length := by
    have size := h.motives.first.1.fields_length
    rwa [motive_length] at size
  have fn : Related S ((methodAfter f F [] C.args (methodInner f F j c C)).subst
      (ms.spineSub (p.spineSub blank))) w w' := method
  have out := d.walk sig h.params.self C.args ⟨M, inM, C, inC, (List.nil_append _).symm⟩
    (d.locals h.params.self) (Agrees.start msp mlen _) fn rel
  have lens := out.1.lengths
  have asp := lens.1
  have alen : a₁.length = C.args.length := by rw [lens.2.2.1, entries_length]
  have csp := lens.2.1
  have clen : a₂.length = C.args.length := by rw [lens.2.2.2, entries_length]
  have shape := d.check.resultShape inM inC
  have agrees := Agrees.overFields (S := S) (f := f) C.args (before := [])
    (Agrees.start msp mlen (p.spineSub blank)) out.1
  have hget : ∀ j' N, F.members[j']? = some N → ∃ m, ms.get j' = some m := by
    intro j' N mj
    obtain ⟨m, _, g, _⟩ := h.motives.motive mj
    exact ⟨m, g⟩
  have hmot : ∀ j' m', ms.get j' = some m' →
      (a₁.spineSub (ms.spineSub (p.spineSub blank)))
        (C.args.length + (F.members.length - 1 - j')) = m' := by
    intro j' m' g
    have key := Tm.spine_get msp g (p.spineSub blank)
    rw [mlen] at key
    rw [show C.args.length + (F.members.length - 1 - j') =
      (F.members.length - 1 - j') + a₁.length by omega, Tm.spine_tail asp]
    exact key
  have res := d.hypWalk (p := p) (ms := ms) (hs := hs) (q := q) (mt := mt) (ht := ht) h
    hget hmot sig C.args (before := []) (done := 0) (l := p.spineSub blank)
    (lq := q.spineSub blank) (σb := ms.spineSub (p.spineSub blank))
    (β := a₁.spineSub (ms.spineSub (p.spineSub blank))) (a := a₁) (c := a₂)
    (W := LambdaP.Full.apps w (C.args.map Arg.kept) a₁)
    (W' := LambdaP.Full.apps w' (C.args.map Arg.kept) a₂) (T := methodResult f F j c C)
    (by simp) ⟨M, inM, C, inC, (List.nil_append _).symm⟩ (d.locals h.params)
    (Agrees.start msp mlen _) asp (by rw [alen]) rfl (fun _ => rfl) out.1 ready
    (by have o := out.2; rw [methodInner_eq] at o; exact o)
  have asp2 : a₂.IsSpine := csp
  have reidx : hypotheses f p ms hs (p.spineSub blank) a₁ (recursives [] 0 C.args)
      (entries f F.params.length 0 C.args) = hypSpine f p ms hs C.args (p.spineSub blank) a₁ :=
    hypotheses_reindex f F p ms hs (p.spineSub blank) a₁ C.args asp alen C.args []
      (List.nil_append _).symm
  have reidx' : hypotheses f q mt ht (q.spineSub blank) a₂ (recursives [] 0 C.args)
      (entries f F.params.length 0 C.args) = hypSpine f q mt ht C.args (q.spineSub blank) a₂ :=
    hypotheses_reindex f F q mt ht (q.spineSub blank) a₂ C.args csp clen C.args []
      (List.nil_append _).symm
  have hsp : (hypSpine f p ms hs C.args (p.spineSub blank) a₁).IsSpine := by
    rw [← reidx]; exact hypotheses_spine _ _ _ _ _ _ _ _
  have hlen : (hypSpine f p ms hs C.args (p.spineSub blank) a₁).length =
      (recursives [] 0 C.args).length := by
    rw [← reidx]; exact hypotheses_length _ _ _ _ _ _ _ _
  obtain ⟨m, _, slot, _⟩ := h.motives.motive member
  have body := methodBody_inst (f := f) (c := c) (F := F) (C := C) (p := p) (a := a₁)
    (hsp := hypSpine f p ms hs C.args (p.spineSub blank) a₁) (m := m) shape.1 shape.2
    h.params.first.1.bound_length h.params.first.1.isSpine msp mlen asp alen hsp hlen slot agrees
  have method' : Related S (resultAt ms j (resultIndices f F C p a₁) (.con f j c p a₁))
      (elimReduct f F C p ms hs a₁ w) (elimReduct f F C q mt ht a₂ w') := by
    unfold elimReduct
    dsimp only
    rw [reidx, reidx']
    have res' := res
    unfold methodResult at res'
    rw [body] at res'
    exact res'
  exact ⟨w, w', get, get', out.1.self, method'⟩

/-- **the eliminator statement holds at every related pair of values.** -/
theorem Presentation.claim (d : Presentation S f F) (sig : Ground S)
    (h : CasesAt S f F lv p ms hs q mt ht) {m : DataMode}
    (rel : DataRel S (meaningOf S) f F p m) : Claim S f F p ms hs q mt ht m := by
  induction rel with
  | @blocked j ix s t bs bt =>
    intro N iy mem inds major
    have rel : Related S (.data f j p ix) s t :=
      (CheckedPair.ofEq sig major).blocked (d.meaning mem h.params.self inds.self) bs bt
    obtain ⟨_, m, _⟩ := (h.result mem inds rel).decode
    exact (CheckedPair.ofEq sig (h.equal d.found mem inds major)).blocked m (bs.elim ..) (bt.elim ..)
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ea eb ra rb fieldsRel one two ih =>
    intro N iy mem inds major
    have eqN : M = N := Option.some.inj (member.symm.trans mem)
    subst eqN
    obtain ⟨_, _, get, get', args, method⟩ := d.reducts sig h member ctor fieldsRel ih
    exact h.iota d sig member ctor inds major ea ra rb args one get get' method
  | done => trivial
  | ordinary e tail ih => exact ih
  | recursive child typed tail ihchild ihtail =>
    exact ⟨fun r z z' c c' w => ihchild z z' c _ (w.rebase _), ihtail⟩

/-- **elimination for every inductive family.** -/
theorem Presentation.eliminates (d : Presentation S f F) (sig : Ground S) :
    Eliminates S f F := by
  intro j M l p ms hs q mt ht ix iy s t mem h inds major
  have ty := d.meaning mem h.params.self inds.self
  have rel := (major.atMeaning ty).2.2.2
  change DataRel S (meaningOf S) f F p (.value j ix s t) at rel
  exact d.claim sig h rel mem inds major.checked.equal

/-- **every checked family has a model** in any interpretation of its prefix. -/
theorem _root_.LambdaP.Full.Family.Checked.openModel {U : Signature} (h : F.Checked U) (sig : Ground S)
    (ext : Extends U S) (ih : Interprets U S) (found : S.families f = some F) :
    FamilyModel S f F := by
  obtain ⟨d⟩ := h.presented ext ih found
  exact d.operations sig (d.eliminates sig)

end LambdaP.Full.Open
