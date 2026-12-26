/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.HypothesisModel

/-!
# supplying the recursion hypotheses to the method

a recursive field gives a recursion hypothesis, an abstraction over the
domains of the field whose body is the eliminator at the child. the semantic
induction supplies those calls, and the hypotheses are applied to the method
one binder at a time.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {F : Family} {f j : Nat} {M : Member} {C : Ctor}
  {p ms hs q mt ht x y a c : Tm} {before rest : List Arg} {l lq σb β : Sub} {k : Bool}

/-- the binder of a recursion hypothesis under the substitution of the method, with the motive
moved under the binders of the field. -/
theorem binder_subst {L : Nat} {ds : List (Bool × Tm)} {β l : Sub} {motive x ix : Tm}
    {mot fields done pos : Nat} {flags : List Bool} {j' : Nat}
    (tele : TeleScoped L 0 ds) (spine : ix.IsSpine) (inside : ix.Scoped (L + ds.length))
    (atMotive : β (done + fields + (mot - 1 - j')) = motive)
    (atField : β (done + (fields - 1 - pos)) = x)
    (agree : ∀ i, i < L → β (skip flags mot i + (fields - pos) + done) = l i) :
    (pis (renameTele (fun i => skip flags mot i + (fields - pos) + done) 0 ds)
      (.app true (LambdaP.Full.apps (.var (ds.length + done + fields + (mot - 1 - j'))) []
          (ix.rename (Ren.upN ds.length fun i => skip flags mot i + (fields - pos) + done)))
        (LambdaP.Full.apps (.var (ds.length + done + (fields - 1 - pos))) (ds.map Prod.fst)
          (varSpine ds.length 0)))).subst β =
      pis (substTele l 0 ds) (.app true
        (LambdaP.Full.apps (under ds motive) [] (ix.subst (Sub.upN ds.length l)))
        (LambdaP.Full.apps (under ds x) (ds.map Prod.fst)
          (varSpine ds.length 0))) := by
  refine (pis_renameTele_subst agree _ ds 0 tele).trans ?_
  congr 1
  rw [Nat.zero_add]
  have motiveAt : (Tm.var (ds.length + done + fields + (mot - 1 - j'))).subst
      (Sub.upN ds.length β) = under ds motive := by
    have key := weaken_subst (.var (done + fields + (mot - 1 - j'))) β ds.length
    simp only [Tm.rename, Tm.subst] at key
    rw [show ds.length + done + fields + (mot - 1 - j') =
      done + fields + (mot - 1 - j') + ds.length by omega]
    simp only [Tm.subst]
    rw [key, atMotive]
  have fieldAt : (Tm.var (ds.length + done + (fields - 1 - pos))).subst
      (Sub.upN ds.length β) = x.rename (· + ds.length) := by
    have key := weaken_subst (.var (done + (fields - 1 - pos))) β ds.length
    simp only [Tm.rename, Tm.subst] at key
    rw [show ds.length + done + (fields - 1 - pos) =
      done + (fields - 1 - pos) + ds.length by omega]
    simp only [Tm.subst]
    rw [key, atField]
  simp only [Tm.subst]
  rw [apps_subst _ _ (spine.rename _), apps_subst _ _ (vars_spine _ _), motiveAt, fieldAt,
    varSpine_subst β ds.length ds.length (Nat.le_refl _), subst_rename_upN inside agree]

/-- every recursive child of the fields already satisfies the eliminator statement. -/
def Ready (S : Place) (f : Nat) (F : Family) (p ms hs q mt ht : Tm) :
    List Arg → Sub → Tm → Tm → Prop
  | [], _, _, _ => True
  | .ordinary _ _ :: rest, l, .cons x s, .cons _ s' =>
      Ready S f F p ms hs q mt ht rest (Sub.cons x l) s s'
  | .recursive _ ds j ix :: rest, l, .cons x s, .cons y s' =>
      (∀ r z z' c c', Tele S (meaningOf S) (ds.map Prod.snd) l r z z' c c' →
        ElimAt S f F p ms hs q mt ht j (ix.subst c) (LambdaP.Full.apps x (ds.map Prod.fst) z)
          (LambdaP.Full.apps y (ds.map Prod.fst) z')) ∧
        Ready S f F p ms hs q mt ht rest l s s'
  | _ :: _, _, _, _ => True

/-- passing an ordinary field between related parameter pairs. -/
theorem Locals.extend' {x y A : Tm} {before rest : List Arg} {k : Bool} {p q : Tm}
    (h : Locals S F p q (before.filterMap Arg.ordinary?) l lq)
    (d : Presentation S f F) (mem : M ∈ F.members) (ctor : C ∈ M.ctors)
    (shape : C.args = before ++ .ordinary k A :: rest)
    (e : Related S (A.subst l) x y) :
    Locals S F p q ((before ++ [Arg.ordinary k A]).filterMap Arg.ordinary?)
      (Sub.cons x l) (Sub.cons y lq) := by
  obtain ⟨ty, sem⟩ := d.types _ _ (.ordinary mem ctor shape)
  rw [List.filterMap_append]
  refine ⟨?_, h.left.cons _ _, h.right.cons _ _⟩
  rw [List.reverse_append, List.append_assoc]
  exact h.env.push ⟨_, ty⟩ (sem h.env.left h.env) e

/-- **the recursion hypotheses of a constructor are applied to the method.** -/
theorem Presentation.hypWalk (d : Presentation S f F) {lv fields : Nat}
    (h : CasesAt S f F lv p ms hs q mt ht) {T : Tm} {τ : Sub}
    (hget : ∀ j' N, F.members[j']? = some N → ∃ m, ms.get j' = some m)
    (hmot : ∀ j' m, ms.get j' = some m → τ (fields + (F.members.length - 1 - j')) = m)
    (sig : Ground S) (rest : List Arg) :
    ∀ {before : List Arg} {done : Nat} {l lq σb β : Sub} {a c W W' : Tm},
    fields = before.length + rest.length →
    Inside F before rest →
    Locals S F p q (before.filterMap Arg.ordinary?) l lq →
    Agrees F before σb l →
    a.IsSpine → a.length = rest.length → a.spineSub σb = τ →
    (∀ m, β (m + done) = τ m) →
    SpineAt S (entries f F.params.length (ordinals before) rest) l a a c →
    Ready S f F p ms hs q mt ht rest l a c →
    Related S ((pis (hypothesisBinders F.members.length fields done
      (recursives (flagsOf before) before.length rest)) T).subst β) W W' →
    Related S (T.subst ((hypSpine f p ms hs rest l a).spineSub β))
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
        have h2' : Related S (t.subst l) x a₁ := h2
        have ready' : Ready S f F p ms hs q mt ht rest (Sub.cons x l) z s' := ready
        have loc' := loc.extend' d mem ctor shape h2'
        have more2 : SpineAt S (entries f F.params.length
            (ordinals (before ++ [Arg.ordinary k t])) rest) (Sub.cons x l) z z s' := by
          simpa [ordinals_snoc, Arg.isOrdinary] using more
        have hf' : fields = (before ++ [Arg.ordinary k t]).length + rest.length := by
          rw [hf]; simp; omega
        have fn' : Related S ((pis (hypothesisBinders F.members.length fields done
            (recursives (flagsOf (before ++ [Arg.ordinary k t]))
              (before ++ [Arg.ordinary k t]).length rest)) T).subst β) W W' := by
          rw [flagsOf_snoc, List.length_append, List.length_singleton]
          exact fn
        have out := ih hf' tail loc' (agrees.ordinary k t x) asp' alen' hτ' hβ more2 ready' fn'
        rw [flagsOf_snoc, List.length_append, List.length_singleton] at out
        exact out
      | recursive k ds j' ix =>
        obtain ⟨child, ready'⟩ := ready
        obtain ⟨N, mj⟩ := d.target mem ctor shape
        obtain ⟨motive, getm⟩ := hget j' N mj
        have use : IndexUse F (before.filterMap Arg.ordinary? ++ ds.map Prod.snd) N ix :=
          IndexUse.child mem ctor shape mj
        have idx := d.check.indexShape use
        have hx : Related S (childType f p ds j' ix l) x a₁ := by
          have e := loc.left.child f k ds j' ix
          have h2' : Related S (((Arg.recursive k ds j' ix).type f F.params.length
              (before.filterMap Arg.ordinary?).length).subst l) x a₁ := h2
          rw [e] at h2'
          exact h2'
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
        have agree : ∀ i, i < ((before.filterMap Arg.ordinary?).reverse ++
            F.params.reverse).length →
            β (skip (flagsOf before) F.members.length i + (fields - before.length) + done) =
              l i := by
          intro i hi
          rw [hβ, ← hτ, show fields - before.length = (Tm.cons x z).length by
            simp [Tm.length, alen', hf], Tm.spine_tail asp]
          exact agrees i hi
        have tsc : TeleScoped ((before.filterMap Arg.ordinary?).reverse ++
            F.params.reverse).length 0 ds := (d.check.domains mem ctor shape).scoped
        have inside : ix.Scoped (((before.filterMap Arg.ordinary?).reverse ++
            F.params.reverse).length + ds.length) := by
          have e := idx.2
          rwa [show ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++
            F.params.reverse).length = ((before.filterMap Arg.ordinary?).reverse ++
              F.params.reverse).length + ds.length by simp; omega] at e
        have fn2 : Related S (.pi k ((pis (renameTele (fun i => skip (flagsOf before)
            F.members.length i + (fields - before.length) + done) 0 ds)
          (.app true (LambdaP.Full.apps (.var (ds.length + done + fields +
              (F.members.length - 1 - j'))) []
            (ix.rename (Ren.upN ds.length fun i => skip (flagsOf before) F.members.length i +
              (fields - before.length) + done)))
          (LambdaP.Full.apps (.var (ds.length + done + (fields - 1 - before.length)))
            (ds.map Prod.fst) (varSpine ds.length 0)))).subst β)
          ((pis (hypothesisBinders F.members.length fields (done + 1)
            (recursives (flagsOf (before ++ [Arg.recursive k ds j' ix]))
              (before ++ [Arg.recursive k ds j' ix]).length rest)) T).subst β.up)) W W' := by
          rw [flagsOf_snoc, List.length_append, List.length_singleton]
          have g := fn
          simp only [recursives, hypBinder_cons] at g
          exact g
        obtain ⟨i, SB, dom⟩ := Related.domain fn2
        have binder := binder_subst (β := β) (l := l) (motive := motive) (x := x)
          (mot := F.members.length) (fields := fields) (done := done) (pos := before.length)
          (flags := flagsOf before) (j' := j') tsc idx.1 inside atMotive atField agree
        rw [binder] at dom fn2
        have rel1 := d.hypRelated sig mem ctor shape mj h getm loc hx child dom
        have applied := Related.step fn2 rel1
        rw [Tm.subst_up_inst] at applied
        have more2 : SpineAt S (entries f F.params.length
            (ordinals (before ++ [Arg.recursive k ds j' ix])) rest) l z z s' := by
          simpa [ordinals_snoc, Arg.isOrdinary] using more
        have hf' : fields = (before ++ [Arg.recursive k ds j' ix]).length + rest.length := by
          rw [hf]; simp; omega
        have fn' : Related S ((pis (hypothesisBinders F.members.length fields (done + 1)
            (recursives (flagsOf (before ++ [Arg.recursive k ds j' ix]))
              (before ++ [Arg.recursive k ds j' ix]).length rest)) T).subst
              (Sub.cons (hypLam f p ms hs l ds j' ix x) β))
            (.app k W (hypLam f p ms hs l ds j' ix x))
            (.app k W' (hypLam f q mt ht lq ds j' ix a₁)) := by
          rw [flagsOf_snoc, List.length_append, List.length_singleton] at applied ⊢
          exact applied
        have out := ih (done := done + 1) (β := Sub.cons (hypLam f p ms hs l ds j' ix x) β) hf'
          tail loc.recursive (agrees.recursive k ds j' ix x) asp' alen' hτ'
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
theorem SpineAt.lengths {es : List Entry} {b : Sub} {x y z : Tm} (h : SpineAt S es b x y z) :
    y.IsSpine ∧ z.IsSpine ∧ y.length = es.length ∧ z.length = es.length := by
  induction h with
  | nil => exact ⟨trivial, trivial, rfl, rfl⟩
  | cons _ _ _ ih =>
    exact ⟨ih.1, ih.2.1, by simp [Tm.length, ih.2.2.1], by simp [Tm.length, ih.2.2.2]⟩
end LambdaP.Full.Open
