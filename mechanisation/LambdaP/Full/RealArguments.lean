/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealFeed

/-!
# arguments of methods at realised constructors
-/

namespace LambdaP.Full

/-- the recursive assertion for one witnessed child, for an eliminator at parameters `p`. -/
def Works (S : Signature) (R : Runtime) (f : Nat) (ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) (p : Tm) (j : Nat) (ix x : Tm) (w : Val) : Prop :=
  Typed S (.elim f j p ms hs ix x) (resultAt ms j ix x) ∧
    ∀ {env v}, Invoke R env (.glob (names j)) (fixed ++ [w]) v →
      Real S R (resultAt ms j ix x) (.elim f j p ms hs ix x) v

/-- the field realisers and recursive assertions in constructor order, at the parameters `p` and
the declaration substitution `l` of the fields so far. an omitted field has no realiser and an
omitted child has only the typing of its recursion hypothesis. -/
inductive Prepared (S : Signature) (R : Runtime) (f : Nat) (ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) (p : Tm) : Sub → List Arg → Tm → List Val → Prop where
  | nil {l} : Prepared S R f ms hs names fixed p l [] .nil []
  | ordinary {l t rest x a w ws} :
      Typed S x (t.subst l) → Real S R (t.subst l) x w →
      Prepared S R f ms hs names fixed p (Sub.cons x l) rest a ws →
      Prepared S R f ms hs names fixed p l (.ordinary true t :: rest) (.cons x a) (w :: ws)
  | erased {l t rest x a ws} :
      Typed S x (t.subst l) → Prepared S R f ms hs names fixed p (Sub.cons x l) rest a ws →
      Prepared S R f ms hs names fixed p l (.ordinary false t :: rest) (.cons x a) ws
  | child {l j ix rest x a w ws} :
      (∃ m, ms.get j = some m) → Typed S x (.data f j p (ix.subst l)) →
      Real S R (.data f j p (ix.subst l)) x w → Works S R f ms hs names fixed p j (ix.subst l) x w →
      Prepared S R f ms hs names fixed p l rest a ws →
      Prepared S R f ms hs names fixed p l (.recursive true [] j ix :: rest) (.cons x a)
        (w :: ws)
  | erasedChild {l j ix rest x a ws} :
      (∃ m, ms.get j = some m) → Typed S x (.data f j p (ix.subst l)) →
      Typed S (.elim f j p ms hs (ix.subst l) x) (resultAt ms j (ix.subst l) x) →
      Prepared S R f ms hs names fixed p l rest a ws →
      Prepared S R f ms hs names fixed p l (.recursive false [] j ix :: rest) (.cons x a) ws

variable {S : Signature} {R : Runtime} {F : Family} {f : Nat} {ms hs a T t p : Tm} {l : Sub}
  {names : Nat → Name} {fixed ws xs : List Val} {args : List Arg} {env : Val}

/-- the runtime tuple has one value per retained field and the kernel spine one term per
argument. -/
theorem Prepared.lengths (h : Prepared S R f ms hs names fixed p l args a ws) :
    ws.length = retained args ∧ a.IsSpine ∧ a.length = args.length := by
  induction h with
  | nil => exact ⟨rfl, trivial, rfl⟩
  | ordinary _ _ _ ih =>
    refine ⟨?_, ih.2.1, congrArg Nat.succ ih.2.2⟩
    rw [retained_cons]; simp only [Arg.kept, ite_true, List.length_cons, ih.1]; omega
  | erased _ _ ih =>
    refine ⟨?_, ih.2.1, congrArg Nat.succ ih.2.2⟩
    rw [retained_cons]; simp only [Arg.kept]; simpa using ih.1
  | child _ _ _ _ _ ih =>
    refine ⟨?_, ih.2.1, congrArg Nat.succ ih.2.2⟩
    rw [retained_cons]; simp only [Arg.kept, ite_true, List.length_cons, ih.1]; omega
  | erasedChild _ _ _ _ ih =>
    refine ⟨?_, ih.2.1, congrArg Nat.succ ih.2.2⟩
    rw [retained_cons]; simp only [Arg.kept]; simpa using ih.1

/-- a field value already in the environment realises its variable slot. -/
theorem Offers.var {i w x} (get : env.look i = some w) (real : Real S R T x w) :
    Offers S R env T x (fun n => some (.var (i + n))) := by
  intro n tail e ext code _ _ _ ev
  cases code
  cases ev with
  | var found =>
    rw [ext.look, get] at found
    cases found
    exact real

/-- apply the field part of the method telescope to the realised tuple. the declared type of each
field is read through the method substitution, which agrees with the declaration substitution. -/
theorem Prepared.fields (d : Presentation S R f F)
    (h : Prepared S R f ms hs names fixed p l args a ws)
    {start : Nat} {before : List Arg} {σ : Sub}
    (inside : Inside F before args) (above : Above F p (before.filterMap Arg.ordinary?) l)
    (agrees : Agrees F before σ l)
    (look : ∀ i w, ws[i]? = some w → env.look (start + i) = some w) :
    Feed S R env ((methodAfter f F before args T).subst σ) t (keptSlots start args)
      (T.subst (a.spineSub σ)) (apps t (args.map Arg.kept) a) := by
  induction h generalizing start before σ t with
  | nil => exact .done
  | @ordinary l₀ A rest x a w ws ty real _ ih =>
    have next := ih (t := .app true t x) (start := start+1) (σ := Sub.cons x σ)
      (before := before ++ [.ordinary true A]) inside.next
      (by simpa [List.filterMap_append, Arg.ordinary?] using above.cons x A)
      (agrees.ordinary true A x) (by
        intro i y g; rw [show start + 1 + i = start + (i + 1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.ordinary true A).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) = A.subst l₀ :=
      agrees.subst (d.argScoped inside)
    rw [same]
    exact .step ty (Offers.var (look 0 w rfl) real) rfl next
  | @erased l₀ A rest x a ws ty _ ih =>
    have next := ih (t := .app false t x) (start := start) (σ := Sub.cons x σ)
      (before := before ++ [.ordinary false A]) inside.next
      (by simpa [List.filterMap_append, Arg.ordinary?] using above.cons x A)
      (agrees.ordinary false A x) look
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.ordinary false A).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) = A.subst l₀ :=
      agrees.subst (d.argScoped inside)
    rw [same]
    exact .skip (fun _ => rfl) ty next
  | @child l₀ j ix rest x a w ws _ ty real _ _ ih =>
    have next := ih (t := .app true t x) (start := start+1) (σ := Sub.cons x σ)
      (before := before ++ [.recursive true [] j ix]) inside.next
      (by simpa [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Arg.ordinary?] using above)
      (agrees.recursive true [] j ix x) (by
        intro i y g; rw [show start + 1 + i = start + (i + 1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.recursive true [] j ix).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) =
        .data f j p (ix.subst l₀) := by
      rw [agrees.subst (d.argScoped inside)]
      exact Flat.fieldType above
    rw [same]
    exact .step ty (Offers.var (look 0 w rfl) real) rfl next
  | @erasedChild l₀ j ix rest x a ws _ ty _ _ ih =>
    have next := ih (t := .app false t x) (start := start) (σ := Sub.cons x σ)
      (before := before ++ [.recursive false [] j ix]) inside.next
      (by simpa [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Arg.ordinary?] using above)
      (agrees.recursive false [] j ix x) look
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.recursive false [] j ix).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) =
        .data f j p (ix.subst l₀) := by
      rw [agrees.subst (d.argScoped inside)]
      exact Flat.fieldType above
    rw [same]
    exact .skip (fun _ => rfl) ty next

/-- the prepared fields are a typed field spine at the declaration substitution. -/
theorem Prepared.typed {Δ : Ctx} {k : Nat} (h : Prepared S R f ms hs names fixed p l args a ws)
    (hk : Δ.length = k) (above : Above F p Δ l) :
    Judg S [] (.fields a (entries f F.params.length k args) l) := by
  induction h generalizing Δ k with
  | nil => exact .nil
  | @ordinary l₀ A rest x a w ws ty _ _ ih =>
    exact .cons ty (ih (Δ := Δ ++ [A]) (by simp [hk, Arg.isOrdinary]) (above.cons x A))
  | @erased l₀ A rest x a ws ty _ ih =>
    exact .cons ty (ih (Δ := Δ ++ [A]) (by simp [hk, Arg.isOrdinary]) (above.cons x A))
  | @child l₀ j ix rest x a w ws _ ty _ _ _ ih =>
    refine .cons ?_ (ih hk above)
    change Typed S x (((Arg.recursive true [] j ix).type f F.params.length k).subst l₀)
    rw [← hk, Flat.fieldType above]; exact ty
  | @erasedChild l₀ j ix rest x a ws _ ty _ _ ih =>
    refine .cons ?_ (ih hk above)
    change Typed S x (((Arg.recursive false [] j ix).type f F.params.length k).subst l₀)
    rw [← hk, Flat.fieldType above]; exact ty

/-- a hypothesis without binders is the eliminator at the substituted indices. -/
theorem direct_hyp {p j ix x b} :
    hypLam f p ms hs b [] j ix x = .elim f j p ms hs (ix.subst b) x := by
  simp only [hypLam, substTele, lams, List.length_nil, Nat.add_zero, Tm.rename_id, Sub.upN,
    List.map_nil, varSpine, apps]

/-- apply the hypothesis part of the method telescope. recursive calls are
valid even in an extension which binds the arguments of a returned closure. `n` is the number of
constructor arguments, `before` the arguments already passed and `rs` the position of the first
retained field of the list in the runtime tuple. the method substitution `σb` and the substitution
`β` under the hypotheses read the declaration substitution `l` through `Agrees`, which is what
converts the indices of a child to the indices of its hypothesis. -/
theorem Prepared.hyps (d : Presentation S R f F) (h : Prepared S R f ms hs names fixed p l args a ws)
    {label rs done n : Nat} {σb β τ : Sub} {before : List Arg}
    (len : n = before.length + args.length) (inside : Inside F before args)
    (agrees : Agrees F before σb l) (hτ : a.spineSub σb = τ) (hβ : ∀ m, β (m + done) = τ m)
    (look : ∀ i w, ws[i]? = some w → xs[rs+i]? = some w)
    (motives : ∀ j m, ms.get j = some m → τ (n + (F.members.length - 1 - j)) = m)
    (closed : ∀ j m, ms.get j = some m → m.Scoped 0) :
    Feed S R (branchEnv fixed label (pack xs))
      ((pis (hypothesisBinders F.members.length n done
        (recursives (flagsOf before) before.length args)) T).subst β)
      t (reqSlots names fixed.length xs.length rs args)
      (T.subst ((hypSpine f p ms hs args l a).spineSub β))
      (apps t ((recursives (flagsOf before) before.length args).map fun r => r.2.2.1)
        (hypSpine f p ms hs args l a)) := by
  induction h generalizing before done σb β rs t with
  | nil => exact .done
  | @ordinary l₀ A rest x a w ws _ _ rdy ih =>
    have asp := rdy.lengths
    have next := ih (before := before ++ [.ordinary true A]) (done := done) (σb := Sub.cons x σb)
      (β := β) (rs := rs + 1) (t := t) (by simp at len ⊢; omega) inside.next
      (agrees.ordinary true A x) hτ hβ
      (by intro i y g; rw [show rs+1+i = rs+(i+1) by omega]; exact look (i+1) y g)
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at next
    simpa [recursives, reqSlots, hypSpine, Arg.isOrdinary] using next
  | @erased l₀ A rest x a ws _ rdy ih =>
    have next := ih (before := before ++ [.ordinary false A]) (done := done) (σb := Sub.cons x σb)
      (β := β) (rs := rs) (t := t) (by simp at len ⊢; omega) inside.next
      (agrees.ordinary false A x) hτ hβ look
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at next
    simpa [recursives, reqSlots, hypSpine, Arg.isOrdinary] using next
  | @child l₀ j ix rest x a w ws get _ _ work rdy ih =>
    obtain ⟨m, get⟩ := get
    obtain ⟨_, asp, alen⟩ := rdy.lengths
    obtain ⟨M, mem, C, ctor, shape⟩ := inside
    obtain ⟨N, mj⟩ := d.target mem ctor shape
    have use : IndexUse F (before.filterMap Arg.ordinary? ++ ([] : List (Bool × Tm)).map Prod.snd)
        N ix := IndexUse.child mem ctor shape mj
    have idx := d.check.indexShape use
    let z := Tm.elim f j p ms hs (ix.subst l₀) x
    have asp' : (Tm.cons x a).IsSpine := asp
    have alen' : (Tm.cons x a).length = rest.length + 1 := by simp [Tm.length, alen]
    have hτ' : a.spineSub (Sub.cons x σb) = τ := hτ
    have tail := ih (t := .app true t z) (before := before ++ [.recursive true [] j ix])
      (done := done + 1) (σb := Sub.cons x σb) (β := Sub.cons z β) (rs := rs + 1)
      (by simp at len ⊢; omega) ⟨M, mem, C, ctor, by rw [shape]; simp⟩
      (agrees.recursive true [] j ix x) hτ' (fun m => hβ m)
      (by intro i y g; rw [show rs+1+i = rs+(i+1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at tail
    have atMotive : β (done + n + (F.members.length - 1 - j)) = m := by
      have e := hβ (n + (F.members.length - 1 - j))
      rw [show n + (F.members.length - 1 - j) + done = done + n + (F.members.length - 1 - j)
        by omega] at e
      rw [e]; exact motives j m get
    have atField : β (done + (n - 1 - before.length)) = x := by
      have e := hβ (n - 1 - before.length)
      rw [show n - 1 - before.length + done = done + (n - 1 - before.length) by omega] at e
      rw [e, ← hτ]
      have size : n - 1 - before.length = (Tm.cons x a).length - 1 - 0 := by
        simp [Tm.length, alen, len]
      rw [size]
      exact Tm.spine_get asp' rfl σb
    have agree : ∀ i, i < ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse).length →
        β (skip (flagsOf before) F.members.length i + (n - before.length) + done) = l₀ i := by
      intro i hi
      rw [hβ, ← hτ, show n - before.length = (Tm.cons x a).length by
        simp [Tm.length, alen, len], Tm.spine_tail asp']
      exact agrees i hi
    have tsc : TeleScoped ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse).length 0
        [] := (d.check.domains mem ctor shape).scoped
    have inScope : ix.Scoped (((before.filterMap Arg.ordinary?).reverse ++
        F.params.reverse).length + ([] : List (Bool × Tm)).length) := by
      have e := idx.2
      rwa [show ((before.filterMap Arg.ordinary? ++ ([] : List (Bool × Tm)).map Prod.snd).reverse ++
        F.params.reverse).length = ((before.filterMap Arg.ordinary?).reverse ++
          F.params.reverse).length + ([] : List (Bool × Tm)).length by simp] at e
    have hmotc : m.Scoped 0 := closed j m get
    have binder := hypBinder_subst (β := β) (l := l₀) (motive := m) (x := x)
      (mot := F.members.length) (fields := n) (done := done) (pos := before.length)
      (flags := flagsOf before) (j' := j) tsc idx.1 inScope hmotc atMotive atField agree
    rw [recursives, hypBinder_cons, pis, Tm.subst, reqSlots, hypSpine, direct_hyp]
    have eq : pis (substTele l₀ 0 []) (Tm.app true
        (apps m [] (Tm.subst (Sub.upN ([] : List (Bool × Tm)).length l₀) ix))
        (apps (Tm.rename (fun x => x + ([] : List (Bool × Tm)).length) x)
          (List.map Prod.fst ([] : List (Bool × Tm))) (varSpine ([] : List (Bool × Tm)).length 0))) =
        resultAt ms j (ix.subst l₀) x := by
      simp only [substTele, pis, List.length_nil, Sub.upN, List.map_nil, varSpine, apps, resultAt,
        get, Option.getD, Nat.add_zero, Tm.rename_id]
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at tail
    simp only [Arg.isOrdinary] at tail
    rw [binder, eq]
    refine .step work.1 ?_ rfl tail
    intro n tail e ext code _ _ _ ev
    cases code
    exact work.2 (RunsTo.child ext (look 0 w rfl) ⟨_, _, ev⟩)
  | @erasedChild l₀ j ix rest x a ws get tx typed rdy ih =>
    obtain ⟨m, get⟩ := get
    obtain ⟨_, asp, alen⟩ := rdy.lengths
    obtain ⟨M, mem, C, ctor, shape⟩ := inside
    obtain ⟨N, mj⟩ := d.target mem ctor shape
    have use : IndexUse F (before.filterMap Arg.ordinary? ++ ([] : List (Bool × Tm)).map Prod.snd)
        N ix := IndexUse.child mem ctor shape mj
    have idx := d.check.indexShape use
    let z := Tm.elim f j p ms hs (ix.subst l₀) x
    have asp' : (Tm.cons x a).IsSpine := asp
    have hτ' : a.spineSub (Sub.cons x σb) = τ := hτ
    have tail := ih (t := .app false t z) (before := before ++ [.recursive false [] j ix])
      (done := done + 1) (σb := Sub.cons x σb) (β := Sub.cons z β) (rs := rs)
      (by simp at len ⊢; omega) ⟨M, mem, C, ctor, by rw [shape]; simp⟩
      (agrees.recursive false [] j ix x) hτ' (fun m => hβ m) look
    rw [← Tm.subst_up_inst] at tail
    have atMotive : β (done + n + (F.members.length - 1 - j)) = m := by
      have e := hβ (n + (F.members.length - 1 - j))
      rw [show n + (F.members.length - 1 - j) + done = done + n + (F.members.length - 1 - j)
        by omega] at e
      rw [e]; exact motives j m get
    have atField : β (done + (n - 1 - before.length)) = x := by
      have e := hβ (n - 1 - before.length)
      rw [show n - 1 - before.length + done = done + (n - 1 - before.length) by omega] at e
      rw [e, ← hτ]
      have size : n - 1 - before.length = (Tm.cons x a).length - 1 - 0 := by
        simp [Tm.length, alen, len]
      rw [size]
      exact Tm.spine_get asp' rfl σb
    have agree : ∀ i, i < ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse).length →
        β (skip (flagsOf before) F.members.length i + (n - before.length) + done) = l₀ i := by
      intro i hi
      rw [hβ, ← hτ, show n - before.length = (Tm.cons x a).length by
        simp [Tm.length, alen, len], Tm.spine_tail asp']
      exact agrees i hi
    have tsc : TeleScoped ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse).length 0
        [] := (d.check.domains mem ctor shape).scoped
    have inScope : ix.Scoped (((before.filterMap Arg.ordinary?).reverse ++
        F.params.reverse).length + ([] : List (Bool × Tm)).length) := by
      have e := idx.2
      rwa [show ((before.filterMap Arg.ordinary? ++ ([] : List (Bool × Tm)).map Prod.snd).reverse ++
        F.params.reverse).length = ((before.filterMap Arg.ordinary?).reverse ++
          F.params.reverse).length + ([] : List (Bool × Tm)).length by simp] at e
    have hmotc : m.Scoped 0 := closed j m get
    have binder := hypBinder_subst (β := β) (l := l₀) (motive := m) (x := x)
      (mot := F.members.length) (fields := n) (done := done) (pos := before.length)
      (flags := flagsOf before) (j' := j) tsc idx.1 inScope hmotc atMotive atField agree
    rw [recursives, hypBinder_cons, pis, Tm.subst, reqSlots, hypSpine, direct_hyp]
    have eq : pis (substTele l₀ 0 []) (Tm.app true
        (apps m [] (Tm.subst (Sub.upN ([] : List (Bool × Tm)).length l₀) ix))
        (apps (Tm.rename (fun x => x + ([] : List (Bool × Tm)).length) x)
          (List.map Prod.fst ([] : List (Bool × Tm))) (varSpine ([] : List (Bool × Tm)).length 0))) =
        resultAt ms j (ix.subst l₀) x := by
      simp only [substTele, pis, List.length_nil, Sub.upN, List.map_nil, varSpine, apps, resultAt,
        get, Option.getD, Nat.add_zero, Tm.rename_id]
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at tail
    simp only [Arg.isOrdinary] at tail
    rw [binder, eq]
    exact .skip (fun _ => rfl) typed tail

end LambdaP.Full
