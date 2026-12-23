/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Tuples

/-!
# applying a method to related fields

the method of a constructor is a function over the field binders. its type
reads the declared types through the renaming that skips motives and recursive
fields, so each step compares that reading with the declaration's own
substitution, and the interpretation of each binder comes from the method.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {F : Family} {f j : Nat} {M : Member} {C : Ctor}
  {p ms w w' x y a c : Tm} {before rest : List Arg} {σb l r : Sub} {k : Bool}

/-- every argument type in a declaration is scoped over its context. -/
theorem Presentation.argScoped (d : Presentation S f F) {arg : Arg}
    (inside : Inside F before (arg :: rest)) :
    (arg.type f F.params.length (ordinals before)).Scoped (argContext F before).length := by
  obtain ⟨M, mem, C, ctor, shape⟩ := inside
  cases arg with
  | ordinary k t => exact (d.types _ _ (.ordinary mem ctor shape)).1.scoped
  | recursive k ds j ix => exact (d.childForm mem ctor shape).scoped

/-- the domain of a related pair of functions is interpreted. -/
theorem Related.domain {k : Bool} {A B u v : Tm} (fn : Related S (.pi k A B) u v) :
    ∃ i T, Meaning S i A T := by
  obtain ⟨_, _, h, _⟩ := fn
  cases h with
  | pi r dom left right eq => cases r.fixed trivial; exact ⟨_, _, dom⟩
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial
  | neutral _ b => exact (b.no_value (.refl _) trivial).elim

/-- **one recursive field is related at the type of its binder**, by the
related functions at every related domain tuple. -/
theorem Presentation.child {k ds ix} (d : Presentation S f F) (sig : CheckedTables S)
    (params : Parameters S F p) (inside : Inside F before (.recursive k ds j ix :: rest))
    (loc : Locals S F p p (before.filterMap Arg.ordinary?) l r) {i T}
    (m : Meaning S i ((Arg.recursive k ds j ix).type f F.params.length (ordinals before)
      |>.subst l) T)
    (typed : El S childSem (childType f p ds j ix l) x y)
    (rel : ∀ z z' c c', Tele S (meaningOf S) (ds.map Prod.snd) l r z z' c c' →
      DataRel S (meaningOf S) f F p
        (.value j (ix.subst c) (LambdaP.Full.apps x (ds.map Prod.fst) z)
          (LambdaP.Full.apps y (ds.map Prod.fst) z'))) :
    Related S ((Arg.recursive k ds j ix).type f F.params.length (ordinals before) |>.subst l)
      x y := by
  obtain ⟨M, mem, C, ctor, shape⟩ := inside
  have shape : C.args = before ++ .recursive k ds j ix :: rest := shape
  have eq := loc.left.child f k ds j ix
  have pair : CheckedPair S ((Arg.recursive k ds j ix).type f F.params.length
      (ordinals before) |>.subst l) x y := by
    rw [show ordinals before = (before.filterMap Arg.ordinary?).length from rfl, eq]
    exact ⟨typed.1, typed.2.1, typed.2.2.1⟩
  have unfolded : (Arg.recursive k ds j ix).type f F.params.length (ordinals before) =
      pis ds (.data f j (varSpine F.params.length (ordinals before + ds.length)) ix) := rfl
  rw [unfolded] at m pair ⊢
  refine Related.tuples (τ := r) sig m pair ?_
  intro z z' c c' w n U mU _
  have ts := d.suffix (covered_domains mem ctor shape)
  have env := w.env ts loc.env
  rw [← List.append_assoc, ← List.reverse_append] at env
  have top := loc.left.along w
  obtain ⟨N, mj⟩ := d.target mem ctor shape
  have inds := d.indices (.child mem ctor shape mj) env top
  unfold Above at top
  rw [List.length_append, List.length_map] at top
  have back : (Tm.data f j (varSpine F.params.length (ordinals before + ds.length)) ix).subst c =
      .data f j p (ix.subst c) := by
    exact congrArg (fun t => Tm.data f j t (ix.subst c)) top
  rw [back] at mU
  rw [← (d.meaning mj params inds.self).unique mU]
  exact rel z z' c c' w

/-- application of related functions at related arguments with one base. -/
theorem Related.step {A B u v : Tm} (fn : Related S (.pi k A B) u v)
    (rel : Related S A x y) : Related S (B.inst x) (.app k u x) (.app k v y) :=
  Related.app fn rel.left rel

/-- **applying the method of a constructor to related fields.** the fields
are read through the declaration as they are applied, and the result is
related at the remaining type. -/
theorem Presentation.walk (d : Presentation S f F) (sig : CheckedTables S)
    (params : Parameters S F p) {T : Tm} (rest : List Arg) {before : List Arg}
    {l r σb : Sub} {a c w w' : Tm} :
    Inside F before rest →
    Locals S F p p (before.filterMap Arg.ordinary?) l r → Agrees F before σb l →
    Related S ((methodAfter f F before rest T).subst σb) w w' →
    DataRel S (meaningOf S) f F p (.fields rest l r a c) →
    SpineAt S (entries f F.params.length (ordinals before) rest) l a a c ∧
      Related S (T.subst (a.spineSub σb)) (LambdaP.Full.apps w (rest.map Arg.kept) a)
        (LambdaP.Full.apps w' (rest.map Arg.kept) c) := by
  induction rest generalizing before l r σb a c w w' with
  | nil =>
    intro _ _ _ fn rel
    cases rel
    exact ⟨.nil, fn⟩
  | cons arg rest ih =>
    intro inside loc agrees fn rel
    have inScope := d.argScoped inside
    have tail := inside.next
    have inside' := inside
    obtain ⟨M, mem, C, ctor, shape⟩ := inside'
    rw [methodAfter_cons] at fn
    change Related S (.pi arg.kept _ _) w w' at fn
    obtain ⟨i, SB, dom⟩ := Related.domain fn
    cases arg with
    | ordinary k t =>
      cases rel with
      | @ordinary _ _ _ _ _ x y s s' e more =>
        have same : (t.rename (skip (flagsOf before) F.members.length)).subst σb =
            t.subst l := agrees.subst inScope
        have dom' : Meaning S i (t.subst l) SB := by rw [← same]; exact dom
        rw [dom'.chosen] at e
        have rel : Related S (t.subst l) x y := ⟨_, _, dom', e⟩
        have rel' : Related S ((t.rename (skip (flagsOf before)
            F.members.length)).subst σb) x y := by rw [same]; exact rel
        have applied := fn.step rel'
        rw [Tm.subst_up_inst] at applied
        have loc' := loc.extend d mem ctor shape rel
        have out := ih tail loc' (agrees.ordinary k t x) applied more
        have inner := out.1
        rw [ordinals_snoc] at inner
        exact ⟨.cons rel.left rel inner, out.2⟩
    | recursive k ds j ix =>
      cases rel with
      | @recursive _ _ _ _ _ _ _ x y s s' child typed more =>
        have same : (((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).rename (skip (flagsOf before) F.members.length)).subst σb =
            ((Arg.recursive k ds j ix).type f F.params.length (ordinals before)).subst l :=
          agrees.subst inScope
        have dom' : Meaning S i (((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).subst l) SB := by rw [← same]; exact dom
        have rel : Related S (((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).subst l) x y := d.child sig params ⟨M, mem, C, ctor, shape⟩ loc dom' typed child
        have rel' : Related S ((((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).rename (skip (flagsOf before)
            F.members.length)).subst σb) x y := by rw [same]; exact rel
        have applied := fn.step rel'
        rw [Tm.subst_up_inst] at applied
        have out := ih tail loc.recursive (agrees.recursive k ds j ix x) applied more
        have inner := out.1
        rw [ordinals_snoc] at inner
        exact ⟨.cons rel.left rel inner, out.2⟩

end LambdaP.Full.Open
