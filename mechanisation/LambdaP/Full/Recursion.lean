/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Reindex

/-!
# supplying the recursion hypotheses of finitary families

a recursive field with no domain binders gives a recursion hypothesis which is
just the eliminator applied to the field. the semantic induction supplies those
calls, and the hypotheses are applied to the method one binder at a time.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j : Nat} {M : Member} {C : Ctor}
  {p ms hs q mt ht x y a c : Tm} {before rest : List Arg} {l lq σb β : Sub} {k : Bool}

/-- a hypothesis abstraction without binders is the eliminator call. -/
theorem hypLam_nil (f : Nat) (P MS HS : Tm) (σ : Sub) (j : Nat) (ix x : Tm) :
    hypLam f P MS HS σ [] j ix x = .elim f j P MS HS (ix.subst σ) x := by
  unfold hypLam
  simp [substTele, lams, varSpine, apps, Sub.upN, Tm.rename_id]

/-- the binder of a recursion hypothesis for a field without domains. -/
theorem hypBinder_nil (mot fields done pos : Nat) (flags : List Bool) (k : Bool) (j : Nat)
    (ix : Tm) (rest) :
    hypothesisBinders mot fields done ((pos, flags, k, [], j, ix) :: rest) =
      (k, .app true (apps (.var (done + fields + (mot - 1 - j))) []
          (ix.rename fun i => skip flags mot i + (fields - pos) + done))
        (.var (done + (fields - 1 - pos)))) :: hypothesisBinders mot fields (done + 1) rest := by
  simp [hypothesisBinders, pis, renameTele, varSpine, apps, Ren.upN]

/-- no recursive field has a domain binder. -/
def Finitary (F : Family) : Prop :=
  ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ before k ds j ix after,
    C.args = before ++ .recursive k ds j ix :: after → ds = []

/-- the eliminator statement at one major premise, for fixed arguments. -/
def ElimAt (S : Signature) (R : Runtime) (f : Nat) (F : Family) (p ms hs q mt ht : Tm)
    (j : Nat) (ix s t : Tm) : Prop :=
  ∀ {N iy}, F.members[j]? = some N →
    SpineAt S R (bound N.indices) (p.spineSub blank) ix ix iy →
    Equal S s t (.data f j p ix) →
    Related S R (resultAt ms j ix s) (.elim f j p ms hs ix s) (.elim f j q mt ht iy t)

/-- every recursive child of the fields already satisfies the eliminator statement. -/
def Ready (S : Signature) (R : Runtime) (f : Nat) (F : Family) (p ms hs q mt ht : Tm) :
    List Arg → Sub → Tm → Tm → Prop
  | [], _, _, _ => True
  | .ordinary _ _ :: rest, l, .cons x s, .cons _ s' =>
      Ready S R f F p ms hs q mt ht rest (Sub.cons x l) s s'
  | .recursive _ ds j ix :: rest, l, .cons x s, .cons y s' =>
      (∀ r z z' c c', Tele S (meaningOf S R) (ds.map Prod.snd) l r z z' c c' →
        ElimAt S R f F p ms hs q mt ht j (ix.subst c) (LambdaP.Full.apps x (ds.map Prod.fst) z)
          (LambdaP.Full.apps y (ds.map Prod.fst) z')) ∧
        Ready S R f F p ms hs q mt ht rest l s s'
  | _ :: _, _, _, _ => True

/-- passing an ordinary field between related parameter pairs. -/
theorem Locals.extend' {x y A : Tm} {before rest : List Arg} {k : Bool} {p q : Tm}
    (h : Locals S R F p q (before.filterMap Arg.ordinary?) l lq)
    (d : Presentation S R f F) (mem : M ∈ F.members) (ctor : C ∈ M.ctors)
    (shape : C.args = before ++ .ordinary k A :: rest)
    (e : Related S R (A.subst l) x y) :
    Locals S R F p q ((before ++ [Arg.ordinary k A]).filterMap Arg.ordinary?)
      (Sub.cons x l) (Sub.cons y lq) := by
  obtain ⟨ty, sem⟩ := d.types _ _ (.ordinary mem ctor shape)
  rw [List.filterMap_append]
  refine ⟨?_, h.left.cons _ _, h.right.cons _ _⟩
  rw [List.reverse_append, List.append_assoc]
  exact h.env.push ⟨_, ty⟩ (sem h.env.left h.env) e


/-- the binder of a recursion hypothesis, read at the base after the fields. -/
theorem hypBinder_inst {mot fields done pos j' : Nat} {flags : List Bool} {ix motive x : Tm}
    {n : Nat}
    (get : ms.get j' = some motive) (spine : ix.IsSpine) (inScope : ix.Scoped n)
    (atMotive : β (done + fields + (mot - 1 - j')) = motive)
    (atField : β (done + (fields - 1 - pos)) = x)
    (agree : ∀ i, i < n → β (skip flags mot i + (fields - pos) + done) = l i) :
    (Tm.app true (LambdaP.Full.apps (.var (done + fields + (mot - 1 - j'))) []
      (ix.rename fun i => skip flags mot i + (fields - pos) + done))
        (.var (done + (fields - 1 - pos)))).subst β =
      resultAt ms j' (ix.subst l) x := by
  have renamed := spine.rename fun i => skip flags mot i + (fields - pos) + done
  simp only [Tm.subst, LambdaP.Full.apps_subst β _ renamed, atMotive, atField, Tm.subst_rename,
    resultAt, get, Option.getD_some]
  rw [Tm.subst_scoped ix n _ l inScope agree]


/-- the recursive field of a constructor found by the field walk has the expected data type. -/
theorem Presentation.childData {k' j' ix} {x y : Tm} {before : List Arg} {p' : Tm}
    (loc : Locals S R F p p' (before.filterMap Arg.ordinary?) l lq)
    (rel : Related S R ((Arg.recursive k' [] j' ix).type f F.params.length (ordinals before)
      |>.subst l) x y) :
    Equal S x y (.data f j' p (ix.subst l)) := by
  have e := rel.checked.equal
  have above := loc.left
  unfold Above at above
  have same : ((Arg.recursive k' [] j' ix).type f F.params.length (ordinals before)).subst l =
      .data f j' p (ix.subst l) := by
    show Tm.subst l (.data f j' (varSpine F.params.length (ordinals before + 0)) ix) = _
    simp only [Tm.subst]
    exact congrArg (fun t => Tm.data f j' t (ix.subst l)) above
  rw [same] at e
  exact e

/-- the index of a recursive field is a scoped spine. -/
theorem Family.Checked.indexShape {Δ : Ctx} {M : Member} {ix : Tm} (h : Family.Checked S F)
    (use : IndexUse F Δ M ix) :
    ix.IsSpine ∧ ix.Scoped (Δ.reverse ++ F.params.reverse).length := by
  cases h with
  | intro _ _ _ _ uses =>
    have u := uses _ _ _ use
    exact ⟨u.isSpine, u.fields_scoped⟩

/-- **the recursion hypotheses of a finitary constructor are applied to the method.** -/
theorem Presentation.hypWalk (d : Presentation S R f F) (fin : Finitary F) {fields : Nat}
    {T : Tm} {τ : Sub}
    (hget : ∀ j' N, F.members[j']? = some N → ∃ m, ms.get j' = some m)
    (hmot : ∀ j' m, ms.get j' = some m → τ (fields + (F.members.length - 1 - j')) = m)
    (rest : List Arg) :
    ∀ {before : List Arg} {done : Nat} {l lq σb β : Sub} {a c W W' : Tm},
    fields = before.length + rest.length →
    Inside F before rest →
    Locals S R F p q (before.filterMap Arg.ordinary?) l lq →
    Agrees F before σb l →
    a.IsSpine → a.length = rest.length → a.spineSub σb = τ →
    (∀ m, β (m + done) = τ m) →
    SpineAt S R (entries f F.params.length (ordinals before) rest) l a a c →
    Ready S R f F p ms hs q mt ht rest l a c →
    Related S R ((pis (hypothesisBinders F.members.length fields done
      (recursives (flagsOf before) before.length rest)) T).subst β) W W' →
    Related S R (T.subst ((hypSpine f p ms hs rest l a).spineSub β))
      (LambdaP.Full.apps W ((recursives (flagsOf before) before.length rest).map fun r => r.2.2.1)
        (hypSpine f p ms hs rest l a))
      (LambdaP.Full.apps W' ((recursives (flagsOf before) before.length rest).map fun r => r.2.2.1)
        (hypSpine f q mt ht rest lq c)) := by
  induction rest with
  | nil =>
    intro before done l lq σb β a c W W' hf inside loc agrees asp alen hτ hβ args ready fn
    cases args
    exact fn
  | cons arg rest ih =>
    intro before done l lq σb β a c W W' hf inside loc agrees asp alen hτ hβ args ready fn
    have tail := inside.next
    obtain ⟨M, mem, C, ctor, shape⟩ := inside
    cases args with
    | @cons e es b x a₀ a₁ z s s' h1 h2 more =>
      have asp' : z.IsSpine := asp
      have alen' : z.length = rest.length := by simpa [Tm.length] using alen
      have hτ' : z.spineSub (Sub.cons x σb) = τ := hτ
      have flagsEq := flagsOf_snoc before arg
      cases arg with
      | ordinary k t =>
        have h2' : Related S R (t.subst l) x a₁ := h2
        have ready' : Ready S R f F p ms hs q mt ht rest (Sub.cons x l) z s' := ready
        have loc' := loc.extend' d mem ctor shape h2'
        have more2 : SpineAt S R (entries f F.params.length
            (ordinals (before ++ [Arg.ordinary k t])) rest) (Sub.cons x l) z z s' := by
          simpa [ordinals_snoc, Arg.isOrdinary] using more
        have hf' : fields = (before ++ [Arg.ordinary k t]).length + rest.length := by
          rw [hf]; simp; omega
        have fn' : Related S R ((pis (hypothesisBinders F.members.length fields done
            (recursives (flagsOf (before ++ [Arg.ordinary k t]))
              (before ++ [Arg.ordinary k t]).length rest)) T).subst β) W W' := by
          rw [flagsOf_snoc, List.length_append, List.length_singleton]
          exact fn
        have out := ih hf' tail loc' (agrees.ordinary k t x) asp' alen' hτ' hβ more2 ready' fn'
        rw [flagsOf_snoc, List.length_append, List.length_singleton] at out
        exact out
      | recursive k ds j' ix =>
        have dsnil := fin M mem C ctor before k ds j' ix rest shape
        subst dsnil
        obtain ⟨child, ready'⟩ := ready
        have elimAt : ElimAt S R f F p ms hs q mt ht j' (ix.subst l) x a₁ :=
          child lq .nil .nil l lq .nil
        obtain ⟨N, mj⟩ := d.target mem ctor shape
        have use : IndexUse F (before.filterMap Arg.ordinary?) N ix := by
          simpa using IndexUse.child mem ctor shape mj
        have inds := d.indices use loc.env loc.left
        have h2' : Related S R (((Arg.recursive k [] j' ix).type f F.params.length
            (ordinals before)).subst l) x a₁ := h2
        have rel0 := elimAt mj inds (Presentation.childData loc h2')
        have getm := hget j' N mj
        obtain ⟨motive, getm⟩ := getm
        have idx := d.check.indexShape use
        have atMotive : β (done + fields + (F.members.length - 1 - j')) = motive := by
          have e := hβ (fields + (F.members.length - 1 - j'))
          rw [show fields + (F.members.length - 1 - j') + done =
            done + fields + (F.members.length - 1 - j') by omega] at e
          rw [e]; exact hmot j' motive getm
        have atField : β (done + (fields - 1 - before.length)) = x := by
          have e := hβ (fields - 1 - before.length)
          rw [show fields - 1 - before.length + done = done + (fields - 1 - before.length)
            by omega] at e
          rw [e, ← hτ]
          have size : fields - 1 - before.length = (Tm.cons x z).length - 1 - 0 := by
            simp [Tm.length, alen', hf]
          rw [size]
          exact Tm.spine_get asp rfl σb
        have agree : ∀ i, i < ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse).length →
            β (skip (flagsOf before) F.members.length i + (fields - before.length) + done) =
              l i := by
          intro i hi
          rw [hβ, ← hτ, show fields - before.length = (Tm.cons x z).length by
            simp [Tm.length, alen', hf], Tm.spine_tail asp]
          exact agrees i hi
        have inst := hypBinder_inst (ms := ms) (β := β) (l := l) (mot := F.members.length)
          (fields := fields) (done := done) (pos := before.length) (flags := flagsOf before)
          getm idx.1 idx.2 atMotive atField agree
        have rel1 : Related S R (resultAt ms j' (ix.subst l) x)
            (hypLam f p ms hs l [] j' ix x) (hypLam f q mt ht lq [] j' ix a₁) := by
          rw [hypLam_nil, hypLam_nil]; exact rel0
        have fn2 := fn
        simp only [recursives] at fn2
        rw [hypBinder_nil] at fn2
        have applied := Related.step fn2 (by rw [inst]; exact rel1)
        rw [Tm.subst_up_inst] at applied
        have more2 : SpineAt S R (entries f F.params.length
            (ordinals (before ++ [Arg.recursive k [] j' ix])) rest) l z z s' := by
          simpa [ordinals_snoc, Arg.isOrdinary] using more
        have hf' : fields = (before ++ [Arg.recursive k [] j' ix]).length + rest.length := by
          rw [hf]; simp; omega
        have fn' : Related S R ((pis (hypothesisBinders F.members.length fields (done + 1)
            (recursives (flagsOf (before ++ [Arg.recursive k [] j' ix]))
              (before ++ [Arg.recursive k [] j' ix]).length rest)) T).subst
              (Sub.cons (hypLam f p ms hs l [] j' ix x) β))
            (.app k W (hypLam f p ms hs l [] j' ix x))
            (.app k W' (hypLam f q mt ht lq [] j' ix a₁)) := by
          rw [flagsOf_snoc, List.length_append, List.length_singleton]
          exact applied
        have out := ih (done := done + 1) (β := Sub.cons (hypLam f p ms hs l [] j' ix x) β) hf'
          tail loc.recursive (agrees.recursive k [] j' ix x) asp' alen' hτ'
          (fun m => hβ m) more2 ready' fn'
        rw [flagsOf_snoc, List.length_append, List.length_singleton] at out
        exact out


/-- moving the right base of a telescope does not change the tuple relation. -/
theorem Tele.rebase {Φ : Tm → Sem} {ts b b' s s' c c'}
    (h : Tele S Φ ts b b' s s' c c') (b'' : Sub) :
    Tele S Φ ts b b'' s s' c (s'.spineSub b'') := by
  induction h generalizing b'' with
  | nil => exact .nil
  | cons e _ ih => exact .cons e (ih (Sub.cons _ b''))

/-- the argument spines of a related telescope relation have the telescope length. -/
theorem SpineAt.lengths {es : List Entry} {b : Sub} {x y z : Tm} (h : SpineAt S R es b x y z) :
    y.IsSpine ∧ z.IsSpine ∧ y.length = es.length ∧ z.length = es.length := by
  induction h with
  | nil => exact ⟨trivial, trivial, rfl, rfl⟩
  | cons _ _ _ ih =>
    exact ⟨ih.1, ih.2.1, by simp [Tm.length, ih.2.2.1], by simp [Tm.length, ih.2.2.2]⟩

/-- the body of the type of a method, after its binders. -/
def methodResult (f : Nat) (F : Family) (j c : Nat) (C : Ctor) : Tm :=
  .app true
    (LambdaP.Full.apps (.var ((recursives [] 0 C.args).length + C.args.length +
      (F.members.length - 1 - j))) []
      (C.result.rename fun i => skip (flagsOf C.args) F.members.length i +
        (recursives [] 0 C.args).length))
    (.con f j c (varSpine F.params.length ((recursives [] 0 C.args).length + C.args.length +
      F.members.length)) (varSpine C.args.length (recursives [] 0 C.args).length))

/-- the part of a method type after its field binders, by its pieces. -/
theorem methodInner_eq (f : Nat) (F : Family) (j c : Nat) (C : Ctor) :
    methodInner f F j c C = pis (hypothesisBinders F.members.length C.args.length 0
      (recursives [] 0 C.args)) (methodResult f F j c C) := rfl

end LambdaP.Full
