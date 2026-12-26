/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealFeed
import LambdaP.Full.RealHypotheses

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

/-- what a function field of a constructor says about the calls of its hypothesis. the child
applied to realised arguments, run by the closures of its runtime value, is a realised child at
which the recursor satisfies its assertion. -/
def ChildLeaf (S : Signature) (R : Runtime) (f : Nat) (ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) (p : Tm) (ds : List (Bool × Tm)) (j : Nat) (ix : Tm)
    (l : Sub) (x : Tm) (w : Val) : Prop :=
  ∀ {s ws c y}, RealArgs S R ds l s ws c → Applied R w ws y →
    Works S R f ms hs names fixed p j (ix.subst c) (apps x (ds.map Prod.fst) s) y

/-- the field realisers and recursive assertions in constructor order, at the parameters `p` and
the declaration substitution `l` of the fields so far. an omitted field has no realiser and an
omitted child has only its typing. -/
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
  | child {l ds j ix rest x a w ws} :
      (∃ m, ms.get j = some m) → Typed S x (childType f p ds j ix l) →
      Real S R (childType f p ds j ix l) x w → ChildLeaf S R f ms hs names fixed p ds j ix l x w →
      Prepared S R f ms hs names fixed p l rest a ws →
      Prepared S R f ms hs names fixed p l (.recursive true ds j ix :: rest) (.cons x a)
        (w :: ws)
  | erasedChild {l ds j ix rest x a ws} :
      (∃ m, ms.get j = some m) → Typed S x (childType f p ds j ix l) →
      Prepared S R f ms hs names fixed p l rest a ws →
      Prepared S R f ms hs names fixed p l (.recursive false ds j ix :: rest) (.cons x a) ws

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
  | erasedChild _ _ _ ih =>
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
  | @child l₀ ds j ix rest x a w ws _ ty real _ _ ih =>
    have next := ih (t := .app true t x) (start := start+1) (σ := Sub.cons x σ)
      (before := before ++ [.recursive true ds j ix]) inside.next
      (by simpa [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Arg.ordinary?] using above)
      (agrees.recursive true ds j ix x) (by
        intro i y g; rw [show start + 1 + i = start + (i + 1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.recursive true ds j ix).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) =
        childType f p ds j ix l₀ := by
      rw [agrees.subst (d.argScoped inside)]
      exact above.child f true ds j ix
    rw [same]
    exact .step ty (Offers.var (look 0 w rfl) real) rfl next
  | @erasedChild l₀ ds j ix rest x a ws _ ty _ ih =>
    have next := ih (t := .app false t x) (start := start) (σ := Sub.cons x σ)
      (before := before ++ [.recursive false ds j ix]) inside.next
      (by simpa [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Arg.ordinary?] using above)
      (agrees.recursive false ds j ix x) look
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.recursive false ds j ix).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) =
        childType f p ds j ix l₀ := by
      rw [agrees.subst (d.argScoped inside)]
      exact above.child f false ds j ix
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
  | @child l₀ ds j ix rest x a w ws _ ty _ _ _ ih =>
    refine .cons ?_ (ih hk above)
    change Typed S x (((Arg.recursive true ds j ix).type f F.params.length k).subst l₀)
    rw [← hk, above.child f true ds j ix]; exact ty
  | @erasedChild l₀ ds j ix rest x a ws _ ty _ ih =>
    refine .cons ?_ (ih hk above)
    change Typed S x (((Arg.recursive false ds j ix).type f F.params.length k).subst l₀)
    rw [← hk, above.child f false ds j ix]; exact ty

/-- apply the hypothesis part of the method telescope. the hypothesis of a function field is the
abstraction over the instantiated domains whose call, run in any extension of the branch
environment, realises it. `n` is the number of constructor arguments, `before` the arguments
already passed and `rs` the position of the first retained field of the list in the runtime tuple.
the method substitution `σb` and the substitution `β` under the hypotheses read the declaration
substitution `l` through `Agrees`, which is what converts the indices of a child to the indices
of its hypothesis. the local environment `loc` follows the ordinary fields, as in the model. -/
theorem Prepared.hyps (world : ModelWorld S R) (d : Presentation S R f F) {lv : Nat}
    (hc : CasesAt S R f F lv p ms hs p ms hs)
    (h : Prepared S R f ms hs names fixed p l args a ws)
    {label rs done n : Nat} {σb β τ : Sub} {before : List Arg}
    (len : n = before.length + args.length) (inside : Inside F before args)
    (agrees : Agrees F before σb l) (loc : Locals S R F p p (before.filterMap Arg.ordinary?) l l)
    (hτ : a.spineSub σb = τ) (hβ : ∀ m, β (m + done) = τ m)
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
  have hp := hc.params.first.1
  have hm := hc.motives.first.1
  have hh := hc.methods.first.1
  induction h generalizing before done σb β rs t with
  | nil => exact .done
  | @ordinary l₀ A rest x a w ws ty _ rdy ih =>
    have asp := rdy.lengths
    obtain ⟨M₁, mem₁, C₁, ctor₁, shape₁⟩ := inside
    have loc' := loc.extend' d mem₁ ctor₁ shape₁ (Interprets.term world.model ty)
    have next := ih (before := before ++ [.ordinary true A]) (done := done) (σb := Sub.cons x σb)
      (β := β) (rs := rs + 1) (t := t) (by simp at len ⊢; omega) (Inside.next ⟨M₁, mem₁, C₁, ctor₁,
        shape₁⟩) (agrees.ordinary true A x) loc' hτ hβ
      (by intro i y g; rw [show rs+1+i = rs+(i+1) by omega]; exact look (i+1) y g)
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at next
    simpa [recursives, reqSlots, hypSpine, Arg.isOrdinary] using next
  | @erased l₀ A rest x a ws ty rdy ih =>
    obtain ⟨M₁, mem₁, C₁, ctor₁, shape₁⟩ := inside
    have loc' := loc.extend' d mem₁ ctor₁ shape₁ (Interprets.term world.model ty)
    have next := ih (before := before ++ [.ordinary false A]) (done := done) (σb := Sub.cons x σb)
      (β := β) (rs := rs) (t := t) (by simp at len ⊢; omega) (Inside.next ⟨M₁, mem₁, C₁, ctor₁,
        shape₁⟩) (agrees.ordinary false A x) loc' hτ hβ look
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at next
    simpa [recursives, reqSlots, hypSpine, Arg.isOrdinary] using next
  | @child l₀ ds j ix rest x a w ws get tx real leaf rdy ih =>
    obtain ⟨m, get⟩ := get
    obtain ⟨_, asp, alen⟩ := rdy.lengths
    obtain ⟨M₁, mem, C₁, ctor, shape⟩ := inside
    obtain ⟨N, mj⟩ := d.target mem ctor shape
    have use : IndexUse F (before.filterMap Arg.ordinary? ++ ds.map Prod.snd) N ix :=
      IndexUse.child mem ctor shape mj
    have idx := d.check.indexShape use
    let z := hypLam f p ms hs l₀ ds j ix x
    have asp' : (Tm.cons x a).IsSpine := asp
    have alen' : (Tm.cons x a).length = rest.length + 1 := by simp [Tm.length, alen]
    have hτ' : a.spineSub (Sub.cons x σb) = τ := hτ
    have tail := ih (t := .app true t z) (before := before ++ [.recursive true ds j ix])
      (done := done + 1) (σb := Sub.cons x σb) (β := Sub.cons z β) (rs := rs + 1)
      (by simp at len ⊢; omega) ⟨M₁, mem, C₁, ctor, by rw [shape]; simp⟩
      (agrees.recursive true ds j ix x) loc.recursive hτ' (fun m => hβ m)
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
        ds := (d.check.domains mem ctor shape).scoped
    have inScope : ix.Scoped (((before.filterMap Arg.ordinary?).reverse ++
        F.params.reverse).length + ds.length) := by
      have e := idx.2
      rwa [show ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++
        F.params.reverse).length = ((before.filterMap Arg.ordinary?).reverse ++
          F.params.reverse).length + ds.length by simp; omega] at e
    have hmotc : m.Scoped 0 := closed j m get
    have binder := hypBinder_subst (β := β) (l := l₀) (motive := m) (x := x)
      (mot := F.members.length) (fields := n) (done := done) (pos := before.length)
      (flags := flagsOf before) (j' := j) tsc idx.1 inScope hmotc atMotive atField agree
    have typed := d.hypTyped mem ctor shape mj hp hm hh get loc tx
    rw [recursives, hypBinder_cons, pis, Tm.subst, reqSlots, hypSpine]
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at tail
    simp only [Arg.isOrdinary] at tail
    rw [binder]
    refine .step typed ?_ rfl tail
    intro k tail' e ext code
    cases code
    change Realises R tail' (abstractions (ds.filter Prod.fst).length (.app
      (applyVars (.glob (names j)) (k + (ds.filter Prod.fst).length + xs.length + 1)
        fixed.length)
      (applyVars (.var (rs + (k + (ds.filter Prod.fst).length))) 0
        (ds.filter Prod.fst).length))) _
    refine d.hypReal world hc mem ctor shape mj get loc tx ?_
    intro s ws' c args steps unfoldings y ev
    obtain ⟨y', applied, inv⟩ := Invoke.leaf (names := names) ext (look 0 w rfl) args.runtime
      ⟨_, _, ev⟩
    exact (leaf args applied).2 inv
  | @erasedChild l₀ ds j ix rest x a ws get tx rdy ih =>
    obtain ⟨m, get⟩ := get
    obtain ⟨_, asp, alen⟩ := rdy.lengths
    obtain ⟨M₁, mem, C₁, ctor, shape⟩ := inside
    obtain ⟨N, mj⟩ := d.target mem ctor shape
    have use : IndexUse F (before.filterMap Arg.ordinary? ++ ds.map Prod.snd) N ix :=
      IndexUse.child mem ctor shape mj
    have idx := d.check.indexShape use
    let z := hypLam f p ms hs l₀ ds j ix x
    have asp' : (Tm.cons x a).IsSpine := asp
    have hτ' : a.spineSub (Sub.cons x σb) = τ := hτ
    have tail := ih (t := .app false t z) (before := before ++ [.recursive false ds j ix])
      (done := done + 1) (σb := Sub.cons x σb) (β := Sub.cons z β) (rs := rs)
      (by simp at len ⊢; omega) ⟨M₁, mem, C₁, ctor, by rw [shape]; simp⟩
      (agrees.recursive false ds j ix x) loc.recursive hτ' (fun m => hβ m) look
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
        ds := (d.check.domains mem ctor shape).scoped
    have inScope : ix.Scoped (((before.filterMap Arg.ordinary?).reverse ++
        F.params.reverse).length + ds.length) := by
      have e := idx.2
      rwa [show ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++
        F.params.reverse).length = ((before.filterMap Arg.ordinary?).reverse ++
          F.params.reverse).length + ds.length by simp; omega] at e
    have hmotc : m.Scoped 0 := closed j m get
    have binder := hypBinder_subst (β := β) (l := l₀) (motive := m) (x := x)
      (mot := F.members.length) (fields := n) (done := done) (pos := before.length)
      (flags := flagsOf before) (j' := j) tsc idx.1 inScope hmotc atMotive atField agree
    have typed := d.hypTyped mem ctor shape mj hp hm hh get loc tx
    rw [recursives, hypBinder_cons, pis, Tm.subst, reqSlots, hypSpine]
    rw [flagsOf_snoc, List.length_append, List.length_singleton] at tail
    simp only [Arg.isOrdinary] at tail
    rw [binder]
    exact .skip (fun _ => rfl) typed tail

end LambdaP.Full
