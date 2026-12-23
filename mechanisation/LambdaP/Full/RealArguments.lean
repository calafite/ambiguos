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

/-- the recursive assertion for one witnessed child. -/
def Works (S : Signature) (R : Runtime) (f : Nat) (ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) (j : Nat) (x : Tm) (w : Val) : Prop :=
  Typed S (.elim f j .nil ms hs .nil x) (resultAt ms j .nil x) ∧
    ∀ {env v}, Invoke R env (.glob (names j)) (fixed ++ [w]) v →
      Real S R (resultAt ms j .nil x) (.elim f j .nil ms hs .nil x) v

/-- the field realisers and recursive assertions in constructor order. -/
inductive Prepared (S : Signature) (R : Runtime) (f : Nat) (ms hs : Tm)
    (names : Nat → Name) (fixed : List Val) : List Arg → Tm → List Val → Prop where
  | nil : Prepared S R f ms hs names fixed [] .nil []
  | ordinary {T rest x a w ws} :
      (T = .litTy ∨ ∃ g j, T = .data g j .nil .nil) →
      Typed S x T → Real S R T x w → Prepared S R f ms hs names fixed rest a ws →
      Prepared S R f ms hs names fixed (.ordinary true T :: rest) (.cons x a) (w :: ws)
  | child {j rest x a w ws} :
      (∃ m, ms.get j = some m) → Typed S x (.data f j .nil .nil) →
      Real S R (.data f j .nil .nil) x w → Works S R f ms hs names fixed j x w →
      Prepared S R f ms hs names fixed rest a ws →
      Prepared S R f ms hs names fixed (.recursive true [] j .nil :: rest) (.cons x a) (w :: ws)

variable {S : Signature} {R : Runtime} {F : Family} {f : Nat} {ms hs a T t : Tm}
  {names : Nat → Name} {fixed ws xs : List Val} {args : List Arg} {env : Val}

/-- the fundamental lemma for a closed field judgement. -/
theorem Interprets.fields {es b} (model : Interprets S S R) (ty : Judg S [] (.fields a es b)) :
    SpineAt S R es b a a a := by
  have h : LinkedFields S R [] es b a a := model ty
  have out := h (ρ := Tm.var) (σ := Tm.var) (τ := Tm.var) .nil .nil
  simpa only [Tm.subst_var] using out

/-- the runtime field tuple and kernel arguments have the declared length. -/
theorem Prepared.lengths (h : Prepared S R f ms hs names fixed args a ws) :
    ws.length = args.length ∧ a.IsSpine ∧ a.length = args.length := by
  induction h with
  | nil => exact ⟨rfl, trivial, rfl⟩
  | ordinary _ _ _ _ ih | child _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1, ih.2.1, congrArg Nat.succ ih.2.2⟩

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

/-- apply the field part of the method telescope to the realised tuple. -/
theorem Prepared.fields (h : Prepared S R f ms hs names fixed args a ws)
    (empty : F.params = []) {start : Nat} {before : List Arg} {σ : Sub}
    (look : ∀ i w, ws[i]? = some w → env.look (start + i) = some w) :
    Feed S R env ((methodAfter f F before args T).subst σ) t (positions start args.length)
      (T.subst (a.spineSub σ)) (apps t (args.map Arg.kept) a) := by
  induction h generalizing start before σ t with
  | nil => exact .done
  | @ordinary A rest x a w ws closed ty real _ ih =>
    have next := ih (t := .app true t x) (start := start+1) (σ := Sub.cons x σ)
      (before := before ++ [.ordinary true A]) (by
        intro i y g; rw [show start + 1 + i = start + (i + 1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.ordinary true A).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) = A := by
      rcases closed with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [same]
    exact .step ty (Offers.var (look 0 w rfl) real) rfl next
  | @child j rest x a w ws _ ty real _ _ ih =>
    have next := ih (t := .app true t x) (start := start+1) (σ := Sub.cons x σ)
      (before := before ++ [.recursive true [] j .nil]) (by
        intro i y g; rw [show start + 1 + i = start + (i + 1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst, empty]
    exact .step ty (Offers.var (look 0 w rfl) real) rfl next

/-- the direct hypothesis has no abstractions or index arguments. -/
theorem direct_hyp {j x b} :
    hypLam f .nil ms hs b [] j .nil x = .elim f j .nil ms hs .nil x := by
  simp only [hypLam, substTele, lams, List.length_nil, Nat.add_zero, Tm.rename_id, Tm.subst,
    List.map_nil, varSpine, apps]

/-- apply the hypothesis part of the method telescope. recursive calls are
valid even in an extension which binds the arguments of a returned closure. -/
theorem Prepared.hyps (h : Prepared S R f ms hs names fixed args a ws)
    {label start mot done : Nat} {b β : Sub} {flags : List Bool}
    (len : xs.length = start + args.length)
    (look : ∀ i w, ws[i]? = some w → xs[start+i]? = some w)
    (motives : ∀ j m, ms.get j = some m → β (done + xs.length + (mot - 1 - j)) = m)
    (fields : ∀ i x, a.get i = some x → β (done + (xs.length - 1 - (start + i))) = x) :
    Feed S R (branchEnv fixed label (pack xs))
      ((pis (hypothesisBinders mot xs.length done (recursives flags start args)) T).subst β)
      t (requests names fixed.length xs.length start args)
      (T.subst ((hypSpine f .nil ms hs args b a).spineSub β))
      (apps t ((recursives flags start args).map fun r => r.2.2.1) (hypSpine f .nil ms hs args b a)) := by
  induction h generalizing start done b β flags t with
  | nil => exact .done
  | @ordinary A rest x a w ws _ _ _ _ ih =>
    rw [List.length_cons] at len
    exact ih (start := start+1) (done := done) (b := Sub.cons x b) (flags := true :: flags)
      (by omega) (by intro i y g; rw [show start+1+i = start+(i+1) by omega]; exact look (i+1) y g)
      motives (by intro i y g; rw [show start+1+i = start+(i+1) by omega]; exact fields (i+1) y g)
  | @child j rest x a w ws get _ _ work _ ih =>
    obtain ⟨m, get⟩ := get
    let z := Tm.elim f j .nil ms hs .nil x
    rw [List.length_cons] at len
    have tail := ih (t := .app true t z) (start := start+1) (done := done+1) (b := b)
      (β := Sub.cons z β) (flags := false :: flags) (by omega)
      (by intro i y g; rw [show start+1+i = start+(i+1) by omega]; exact look (i+1) y g)
      (by
        intro k m g
        rw [show done+1+xs.length+(mot-1-k) = done+xs.length+(mot-1-k)+1 by omega]
        exact motives k m g)
      (by
        intro i y g
        rw [show done+1+(xs.length-1-(start+1+i)) = done+(xs.length-1-(start+(i+1)))+1 by omega]
        exact fields (i+1) y g)
    rw [← Tm.subst_up_inst] at tail
    rw [recursives, hypBinder_cons, pis, Tm.subst, requests, hypSpine, direct_hyp]
    have eq : Tm.app true (β (done + xs.length + (mot - 1 - j))) (β (done + (xs.length - 1 - start))) =
        resultAt ms j .nil x := by
      have field := fields 0 x rfl
      rw [Nat.add_zero] at field
      rw [motives j m get, field, resultAt, get]; rfl
    change Feed _ _ _ (.pi true (.app true (β (0 + done + xs.length + (mot - 1 - j)))
      (β (0 + done + (xs.length - 1 - start)))) _) _ _ _ _
    rw [Nat.zero_add, eq]
    refine .step work.1 ?_ rfl tail
    intro n tail e ext code _ _ _ ev
    cases code
    exact work.2 (RunsTo.child ext (look 0 w rfl) ⟨_, _, ev⟩)

end LambdaP.Full
