/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Tuples

/-!
# applying a method to related fields

the method of a constructor is a function over the field binders. its type
reads the declared types through the renaming that skips motives and recursive
fields, so each step compares that reading with the declaration's own
substitution, and the interpretation of each binder comes from the method.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j : Nat} {M : Member} {C : Ctor}
  {p ms w w' x y a c : Tm} {before rest : List Arg} {σb l r : Sub} {k : Bool}

/-- the method substitution reads each ordinary variable as the declaration does. -/
def Agrees (F : Family) (before : List Arg) (σb l : Sub) : Prop :=
  ∀ i, i < (argContext F before).length →
    σb (skip (flagsOf before) F.members.length i) = l i

/-- the size of the context of an argument. -/
theorem argContext_length (F : Family) (before : List Arg) :
    (argContext F before).length = ordinals before + F.params.length := by
  simp [argContext, ordinals]

/-- before any field, the motives are the only difference. -/
theorem Agrees.start (sp : ms.IsSpine) (len : ms.length = F.members.length) (b : Sub) :
    Agrees F [] (ms.spineSub b) b := by
  intro i _
  simp only [flagsOf, List.map_nil, List.reverse_nil, skip]
  rw [← len]
  exact Tm.spine_tail sp b i

/-- an ordinary field extends both substitutions by the same term. -/
theorem Agrees.ordinary (h : Agrees F before σb l) (k : Bool) (t x : Tm) :
    Agrees F (before ++ [.ordinary k t]) (Sub.cons x σb) (Sub.cons x l) := by
  intro i hi
  have e : argContext F (before ++ [.ordinary k t]) = t :: argContext F before := by
    simp [argContext, Arg.ordinary?]
  rw [e, List.length_cons] at hi
  rw [skip_snoc]
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

/-- a recursive field extends only the method substitution. -/
theorem Agrees.recursive (h : Agrees F before σb l) (k : Bool) (ds : List (Bool × Tm))
    (j : Nat) (ix x : Tm) :
    Agrees F (before ++ [.recursive k ds j ix]) (Sub.cons x σb) l := by
  intro i hi
  have e : argContext F (before ++ [.recursive k ds j ix]) = argContext F before := by
    simp [argContext, Arg.ordinary?]
  rw [e] at hi
  rw [skip_snoc]
  exact h i hi

/-- a scoped type reads the same through the method as through the declaration. -/
theorem Agrees.subst (h : Agrees F before σb l) {t : Tm}
    (inScope : t.Scoped (argContext F before).length) :
    (t.rename (skip (flagsOf before) F.members.length)).subst σb = t.subst l := by
  rw [Tm.subst_rename]
  exact Tm.subst_scoped t _ _ _ inScope h

/-- every argument type in a declaration is scoped over its context. -/
theorem Presentation.argScoped (d : Presentation S R f F) {arg : Arg}
    (inside : Inside F before (arg :: rest)) :
    (arg.type f F.params.length (ordinals before)).Scoped (argContext F before).length := by
  obtain ⟨M, mem, C, ctor, shape⟩ := inside
  cases arg with
  | ordinary k t => exact (d.types _ _ (.ordinary mem ctor shape)).1.scoped
  | recursive k ds j ix => exact (d.childForm mem ctor shape).scoped

/-- the domain of a related pair of functions is interpreted. -/
theorem Related.domain {k : Bool} {A B u v : Tm} (fn : Related S R (.pi k A B) u v) :
    ∃ i T, Meaning S R i A T := by
  obtain ⟨_, _, h, _⟩ := fn
  cases h with
  | pi r dom left right eq => cases r.fixed trivial; exact ⟨_, _, dom⟩
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial


/-- the type of the method after some fields, with their binders still open. -/
abbrev methodAfter (f : Nat) (F : Family) (before rest : List Arg) (T : Tm) : Tm :=
  pis (fieldBinders f F.params.length F.members.length (flagsOf before) (ordinals before) rest) T

/-- **one recursive field is related at the type of its binder**, by the
related functions at every related domain tuple. -/
theorem Presentation.child {k ds ix} (d : Presentation S R f F) (sig : Ordered S)
    (params : Parameters S R F p) (inside : Inside F before (.recursive k ds j ix :: rest))
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) l r) {i T}
    (m : Meaning S R i ((Arg.recursive k ds j ix).type f F.params.length (ordinals before)
      |>.subst l) T)
    (typed : El S { rel := fun _ _ => True, real := fun _ _ => True } (childType f p ds j ix l) x y)
    (rel : ∀ z z' c c', Tele S (meaningOf S R) (ds.map Prod.snd) l r z z' c c' →
      DataRel S (meaningOf S R) f F p
        (.value j (ix.subst c) (LambdaP.Full.apps x (ds.map Prod.fst) z)
          (LambdaP.Full.apps y (ds.map Prod.fst) z'))) :
    Related S R ((Arg.recursive k ds j ix).type f F.params.length (ordinals before) |>.subst l)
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
  have top := loc.left.tele w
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


/-- the flags after one more field. -/
theorem flagsOf_snoc (before : List Arg) (a : Arg) :
    flagsOf (before ++ [a]) = a.isOrdinary :: flagsOf before := by simp [flagsOf]

/-- the count of ordinary fields after one more field. -/
theorem ordinals_snoc (before : List Arg) (a : Arg) :
    ordinals (before ++ [a]) = if a.isOrdinary then ordinals before + 1 else ordinals before := by
  cases a <;> simp [ordinals, Arg.ordinary?, Arg.isOrdinary]

/-- the method type after one field is a product over its renamed type. -/
theorem methodAfter_cons {T : Tm} (arg : Arg) :
    methodAfter f F before (arg :: rest) T =
      .pi arg.kept ((arg.type f F.params.length (ordinals before)).rename
        (skip (flagsOf before) F.members.length)) (methodAfter f F (before ++ [arg]) rest T) := by
  unfold methodAfter
  rw [flagsOf_snoc, ordinals_snoc]
  rfl

/-- application of related functions at related arguments with one base. -/
theorem Related.step {A B u v : Tm} (fn : Related S R (.pi k A B) u v)
    (rel : Related S R A x y) : Related S R (B.inst x) (.app k u x) (.app k v y) :=
  Related.app fn rel.left rel

/-- **applying the method of a constructor to related fields.** the fields
are read through the declaration as they are applied, and the result is
related at the remaining type. -/
theorem Presentation.walk (d : Presentation S R f F) (sig : Ordered S)
    (params : Parameters S R F p) {T : Tm} (rest : List Arg) {before : List Arg}
    {l r σb : Sub} {a c w w' : Tm} :
    Inside F before rest →
    Locals S R F p p (before.filterMap Arg.ordinary?) l r → Agrees F before σb l →
    Related S R ((methodAfter f F before rest T).subst σb) w w' →
    DataRel S (meaningOf S R) f F p (.fields rest l r a c) →
    SpineAt S R (entries f F.params.length (ordinals before) rest) l a a c ∧
      Related S R (T.subst (a.spineSub σb)) (LambdaP.Full.apps w (rest.map Arg.kept) a)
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
    change Related S R (.pi arg.kept _ _) w w' at fn
    obtain ⟨i, SB, dom⟩ := Related.domain fn
    cases arg with
    | ordinary k t =>
      cases rel with
      | @ordinary _ _ _ _ _ x y s s' e more =>
        have same : (t.rename (skip (flagsOf before) F.members.length)).subst σb =
            t.subst l := agrees.subst inScope
        have dom' : Meaning S R i (t.subst l) SB := by rw [← same]; exact dom
        rw [dom'.chosen] at e
        have rel : Related S R (t.subst l) x y := ⟨_, _, dom', e⟩
        have rel' : Related S R ((t.rename (skip (flagsOf before)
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
        have dom' : Meaning S R i (((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).subst l) SB := by rw [← same]; exact dom
        have rel : Related S R (((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).subst l) x y := d.child sig params ⟨M, mem, C, ctor, shape⟩ loc dom' typed child
        have rel' : Related S R ((((Arg.recursive k ds j ix).type f F.params.length
            (ordinals before)).rename (skip (flagsOf before)
            F.members.length)).subst σb) x y := by rw [same]; exact rel
        have applied := fn.step rel'
        rw [Tm.subst_up_inst] at applied
        have out := ih tail loc.recursive (agrees.recursive k ds j ix x) applied more
        have inner := out.1
        rw [ordinals_snoc] at inner
        exact ⟨.cons rel.left rel inner, out.2⟩

end LambdaP.Full
