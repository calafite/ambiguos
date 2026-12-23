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
    (names : Nat → Name) (fixed : List Val) (p : Tm) (j : Nat) (x : Tm) (w : Val) : Prop :=
  Typed S (.elim f j p ms hs .nil x) (resultAt ms j .nil x) ∧
    ∀ {env v}, Invoke R env (.glob (names j)) (fixed ++ [w]) v →
      Real S R (resultAt ms j .nil x) (.elim f j p ms hs .nil x) v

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
  | child {l j rest x a w ws} :
      (∃ m, ms.get j = some m) → Typed S x (.data f j p .nil) →
      Real S R (.data f j p .nil) x w → Works S R f ms hs names fixed p j x w →
      Prepared S R f ms hs names fixed p l rest a ws →
      Prepared S R f ms hs names fixed p l (.recursive true [] j .nil :: rest) (.cons x a)
        (w :: ws)
  | erasedChild {l j rest x a ws} :
      (∃ m, ms.get j = some m) → Typed S x (.data f j p .nil) →
      Typed S (.elim f j p ms hs .nil x) (resultAt ms j .nil x) →
      Prepared S R f ms hs names fixed p l rest a ws →
      Prepared S R f ms hs names fixed p l (.recursive false [] j .nil :: rest) (.cons x a) ws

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
  | @child l₀ j rest x a w ws _ ty real _ _ ih =>
    have next := ih (t := .app true t x) (start := start+1) (σ := Sub.cons x σ)
      (before := before ++ [.recursive true [] j .nil]) inside.next
      (by simpa [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Arg.ordinary?] using above)
      (agrees.recursive true [] j .nil x) (by
        intro i y g; rw [show start + 1 + i = start + (i + 1) by omega]; exact look (i+1) y g)
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.recursive true [] j Tm.nil).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) = .data f j p .nil := by
      rw [agrees.subst (d.argScoped inside)]
      exact Shallow.fieldType above
    rw [same]
    exact .step ty (Offers.var (look 0 w rfl) real) rfl next
  | @erasedChild l₀ j rest x a ws _ ty _ _ ih =>
    have next := ih (t := .app false t x) (start := start) (σ := Sub.cons x σ)
      (before := before ++ [.recursive false [] j .nil]) inside.next
      (by simpa [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Arg.ordinary?] using above)
      (agrees.recursive false [] j .nil x) look
    rw [← Tm.subst_up_inst] at next
    rw [methodAfter_cons, Tm.subst]
    have same : ((Arg.recursive false [] j Tm.nil).type f F.params.length (ordinals before)
        |>.rename (skip (flagsOf before) F.members.length) |>.subst σ) = .data f j p .nil := by
      rw [agrees.subst (d.argScoped inside)]
      exact Shallow.fieldType above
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
  | @child l₀ j rest x a w ws _ ty _ _ _ ih =>
    refine .cons ?_ (ih hk above)
    change Typed S x (((Arg.recursive true [] j Tm.nil).type f F.params.length k).subst l₀)
    rw [← hk, Shallow.fieldType above]; exact ty
  | @erasedChild l₀ j rest x a ws _ ty _ _ ih =>
    refine .cons ?_ (ih hk above)
    change Typed S x (((Arg.recursive false [] j Tm.nil).type f F.params.length k).subst l₀)
    rw [← hk, Shallow.fieldType above]; exact ty

/-- the direct hypothesis has no abstractions or index arguments. -/
theorem direct_hyp {p j x b} :
    hypLam f p ms hs b [] j .nil x = .elim f j p ms hs .nil x := by
  simp only [hypLam, substTele, lams, List.length_nil, Nat.add_zero, Tm.rename_id, Tm.subst,
    List.map_nil, varSpine, apps]

/-- apply the hypothesis part of the method telescope. recursive calls are
valid even in an extension which binds the arguments of a returned closure. `n` is the number of
constructor arguments, `pos` the position of the first argument of the list in them, and `rs`
the position of its first retained field in the runtime tuple. -/
theorem Prepared.hyps (h : Prepared S R f ms hs names fixed p l args a ws)
    {label pos rs mot done n : Nat} {b β : Sub} {flags : List Bool}
    (len : n = pos + args.length)
    (look : ∀ i w, ws[i]? = some w → xs[rs+i]? = some w)
    (motives : ∀ j m, ms.get j = some m → β (done + n + (mot - 1 - j)) = m)
    (fields : ∀ i x, a.get i = some x → β (done + (n - 1 - (pos + i))) = x) :
    Feed S R (branchEnv fixed label (pack xs))
      ((pis (hypothesisBinders mot n done (recursives flags pos args)) T).subst β)
      t (reqSlots names fixed.length xs.length rs args)
      (T.subst ((hypSpine f p ms hs args b a).spineSub β))
      (apps t ((recursives flags pos args).map fun r => r.2.2.1) (hypSpine f p ms hs args b a)) := by
  induction h generalizing pos rs done b β flags t with
  | nil => exact .done
  | @ordinary l₀ A rest x a w ws _ _ _ ih =>
    rw [List.length_cons] at len
    exact ih (pos := pos+1) (rs := rs+1) (done := done) (b := Sub.cons x b) (flags := true :: flags)
      (by omega) (by intro i y g; rw [show rs+1+i = rs+(i+1) by omega]; exact look (i+1) y g)
      motives (by intro i y g; rw [show pos+1+i = pos+(i+1) by omega]; exact fields (i+1) y g)
  | @erased l₀ A rest x a ws _ _ ih =>
    rw [List.length_cons] at len
    exact ih (pos := pos+1) (rs := rs) (done := done) (b := Sub.cons x b) (flags := true :: flags)
      (by omega) look
      motives (by intro i y g; rw [show pos+1+i = pos+(i+1) by omega]; exact fields (i+1) y g)
  | @child l₀ j rest x a w ws get _ _ work _ ih =>
    obtain ⟨m, get⟩ := get
    let z := Tm.elim f j p ms hs .nil x
    rw [List.length_cons] at len
    have tail := ih (t := .app true t z) (pos := pos+1) (rs := rs+1) (done := done+1) (b := b)
      (β := Sub.cons z β) (flags := false :: flags) (by omega)
      (by intro i y g; rw [show rs+1+i = rs+(i+1) by omega]; exact look (i+1) y g)
      (by
        intro k m g
        rw [show done+1+n+(mot-1-k) = done+n+(mot-1-k)+1 by omega]
        exact motives k m g)
      (by
        intro i y g
        rw [show done+1+(n-1-(pos+1+i)) = done+(n-1-(pos+(i+1)))+1 by omega]
        exact fields (i+1) y g)
    rw [← Tm.subst_up_inst] at tail
    rw [recursives, hypBinder_cons, pis, Tm.subst, reqSlots, hypSpine, direct_hyp]
    have eq : Tm.app true (β (done + n + (mot - 1 - j))) (β (done + (n - 1 - pos))) =
        resultAt ms j .nil x := by
      have field := fields 0 x rfl
      rw [Nat.add_zero] at field
      rw [motives j m get, field, resultAt, get]; rfl
    change Feed _ _ _ (.pi true (.app true (β (0 + done + n + (mot - 1 - j)))
      (β (0 + done + (n - 1 - pos)))) _) _ _ _ _
    rw [Nat.zero_add, eq]
    refine .step work.1 ?_ rfl tail
    intro n tail e ext code _ _ _ ev
    cases code
    exact work.2 (RunsTo.child ext (look 0 w rfl) ⟨_, _, ev⟩)
  | @erasedChild l₀ j rest x a ws get tx typed _ ih =>
    obtain ⟨m, get⟩ := get
    let z := Tm.elim f j p ms hs .nil x
    rw [List.length_cons] at len
    have tail := ih (t := .app false t z) (pos := pos+1) (rs := rs) (done := done+1) (b := b)
      (β := Sub.cons z β) (flags := false :: flags) (by omega) look
      (by
        intro k m g
        rw [show done+1+n+(mot-1-k) = done+n+(mot-1-k)+1 by omega]
        exact motives k m g)
      (by
        intro i y g
        rw [show done+1+(n-1-(pos+1+i)) = done+(n-1-(pos+(i+1)))+1 by omega]
        exact fields (i+1) y g)
    rw [← Tm.subst_up_inst] at tail
    rw [recursives, hypBinder_cons, pis, Tm.subst, reqSlots, hypSpine, direct_hyp]
    have eq : Tm.app true (β (done + n + (mot - 1 - j))) (β (done + (n - 1 - pos))) =
        resultAt ms j .nil x := by
      have field := fields 0 x rfl
      rw [Nat.add_zero] at field
      rw [motives j m get, field, resultAt, get]; rfl
    change Feed _ _ _ (.pi false (.app true (β (0 + done + n + (mot - 1 - j)))
      (β (0 + done + (n - 1 - pos)))) _) _ _ _ _
    rw [Nat.zero_add, eq]
    exact .skip (fun _ => rfl) typed tail

end LambdaP.Full
