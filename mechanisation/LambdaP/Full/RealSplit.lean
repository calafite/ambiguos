/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealRecursors

/-!
# running a source case

a source case evaluates its scrutinee and then one clause. it calls no recursor. the typing of the
selected method at the fields and at the recursion hypotheses is the one of the recursor, and the
runtime reads the retained fields only.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime} {F : Family} {M : Member} {C : Ctor} {P : Program}
  {f j c l n : Nat} {ms hs s p ix a t A T y : Tm} {names : Nat → Name} {fixed xs : List Val}
  {args : List Arg} {ρ : Layout}

/-- every position of the flattened constructors is the position of one method. -/
theorem Family.constructorAt (h : F.constructors[n]? = some (j, c, C)) :
    ∃ M, F.members[j]? = some M ∧ M.ctors[c]? = some C ∧ n = F.methodIndex j c := by
  suffices ∀ (blocks : List Member) (k n : Nat),
      ((blocks.zipIdx k).map fun (N, i) =>
        N.ctors.zipIdx.map fun (D, d) => (i, d, D)).flatten[n]? = some (j, c, C) →
      ∃ i M, j = k + i ∧ blocks[i]? = some M ∧ M.ctors[c]? = some C ∧
        n = ((blocks.take i).map fun N => N.ctors.length).sum + c by
    obtain ⟨i, M, e, mem, ctor, size⟩ := this F.members 0 n (by
      simpa [Family.constructors] using h)
    rw [Nat.zero_add] at e
    subst e
    exact ⟨M, mem, ctor, size⟩
  intro blocks
  induction blocks with
  | nil => intro _ _ h; simp at h
  | cons N ns ih =>
    intro k n h
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons] at h
    by_cases small : n < N.ctors.length
    · rw [List.getElem?_append_left (by simpa using small), List.getElem?_map,
        List.getElem?_zipIdx] at h
      obtain ⟨⟨D, d⟩, here, eq⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨D', at_, same⟩ := Option.map_eq_some_iff.1 here
      cases same
      cases eq
      exact ⟨0, N, rfl, rfl, by simpa using at_, by simp⟩
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_zipIdx] at h
      obtain ⟨i, M, e, mem, ctor, size⟩ := ih (k + 1) (n - N.ctors.length) h
      refine ⟨i + 1, M, by omega, mem, ctor, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

/-- the branch selected by a tag is the clause of one method. -/
theorem select_clause {S : Signature} {names : Nat → Name} {hs : Tm} (spine : hs.IsSpine) :
    ∀ {cs : List (Option (Nat × Nat × List Binder))} {table code : Expr} {label : Nat},
      eraseWith S names ρ (.clauses cs) hs = some table → table.select label = some code →
      ∃ n m count bs, cs[n]? = some (some (label, count, bs)) ∧ hs.get n = some m ∧
        (methodBody (bs.map Prod.fst) m).isSome = true ∧
        eraseWith S names (ρ.under count) (.body bs) m = some code := by
  induction hs with
  | nil =>
    intro cs table code label er sel
    cases cs with
    | nil => cases er; cases sel
    | cons => cases er
  | cons a rest _ ih =>
    intro cs table code label er sel
    rcases cs with _ | ⟨_ | ⟨t, count, bs⟩, cs⟩
    · cases er
    · simp only [eraseWith] at er
      obtain ⟨n, m, count, bs, at_, out⟩ := ih spine er sel
      exact ⟨n + 1, m, count, bs, at_, out⟩
    · simp only [eraseWith] at er
      split at er
      · rename_i strip
        obtain ⟨x, y, here, more, rfl⟩ := binaryCode er
        simp only [Expr.select] at sel
        split at sel
        · rename_i same
          subst same
          cases sel
          exact ⟨0, a, count, bs, rfl, rfl, strip, here⟩
        · obtain ⟨n, m, count, bs, at_, out⟩ := ih spine more sel
          exact ⟨n + 1, m, count, bs, at_, out⟩
      · cases er
  | _ => exact spine.elim

/-- the slots of a method and the binders of its clause agree: the marks are equal, and a binder
with a position has the slot which reads this position. -/
inductive Aligned (size : Nat) : List Slot → List Binder → Prop where
  | nil : Aligned size [] []
  | cons {slot b slots bs} : slot.mark = b.1 →
      (∀ i, b.2 = some i → i < size ∧ slot 0 = some (.var i)) →
      Aligned size slots bs → Aligned size (slot :: slots) (b :: bs)

/-- alignment of the fields and of the hypotheses. -/
theorem Aligned.append {size : Nat} {slots more : List Slot} {bs cs : List Binder}
    (h : Aligned size slots bs) (g : Aligned size more cs) :
    Aligned size (slots ++ more) (bs ++ cs) := by
  induction h with
  | nil => exact g
  | cons mark read _ ih => exact .cons mark read ih

/-- alignment of two lists made from one list. -/
theorem Aligned.map {size : Nat} {α : Type} {slot : α → Slot} {b : α → Binder} (as : List α)
    (mark : ∀ x ∈ as, (slot x).mark = (b x).1)
    (read : ∀ x ∈ as, ∀ i, (b x).2 = some i → i < size ∧ slot x 0 = some (.var i)) :
    Aligned size (as.map slot) (as.map b) := by
  induction as with
  | nil => exact .nil
  | cons x as ih =>
    exact .cons (mark x (List.mem_cons_self ..)) (read x (List.mem_cons_self ..))
      (ih (fun y m => mark y (List.mem_cons_of_mem _ m))
        fun y m => read y (List.mem_cons_of_mem _ m))

/-- the position of a retained field is below the number of retained fields. -/
theorem retained_lt {x : Arg} {i : Nat} (at_ : args[i]? = some x) (kept : x.kept = true) :
    retained (args.take i) < retained args := by
  induction args generalizing i with
  | nil => cases at_
  | cons b rest ih =>
    cases i with
    | zero =>
      cases at_
      rw [retained_cons, kept]
      simp only [List.take_zero, retained, List.filter_nil, List.length_nil, ite_true]
      omega
    | succ i =>
      rw [List.take_succ_cons, retained_cons, retained_cons]
      have := ih at_
      omega

/-- **the clause of a constructor binds what the recursor passes to its method**, except the code of
the recursion hypotheses. -/
theorem clause_aligned (names : Nat → Name) (fixed : Nat) (args : List Arg) :
    Aligned (retained args) (fieldSlots args ++ calls names fixed args) (clauseBinders args) := by
  refine .append (.map _ ?_ ?_) (.map _ ?_ ?_)
  · rintro ⟨x, i⟩ _
    cases h : x.kept <;> simp [Slot.mark, h]
  · rintro ⟨x, i⟩ mem q e
    have at_ := (List.mem_zipIdx_iff_getElem?.1 mem)
    cases h : x.kept with
    | false => simp [h] at e
    | true =>
      simp only [h, ite_true, Option.some.injEq] at e
      subst e
      exact ⟨retained_lt at_ h, by simp [h]⟩
  · rintro ⟨_, _, k, _, _, _⟩ _
    cases k <;> simp [Slot.mark]
  · rintro _ _ _ e
    cases e

/-- the chain of the recursor for a method, read in the environment of a source case. -/
theorem Feed.entered {label : Nat} {slots : List Slot} {bs : List Binder}
    (h : Feed S R (branchEnv fixed label (pack xs)) A t slots T y)
    (same : Aligned xs.length slots bs) (env : Val) :
    Entered S R ((pack xs).extend env) A t bs T y := by
  induction h generalizing bs with
  | done => cases same; exact .done
  | @step A B t x slot slots T y arg offer code _ ih =>
    cases same with
    | @cons _ b _ bs mark read rest =>
      obtain ⟨k, position⟩ := b
      cases (mark.symm.trans code : k = true)
      refine .step arg (fun i e => ?_) (ih rest)
      obtain ⟨small, var⟩ := read i e
      have get : xs[i]? = some xs[i] := List.getElem?_eq_getElem small
      exact ⟨xs[i], pack_field _ get,
        offer .nil var _ _ _ (.var (pack_field _ get))⟩
  | @skip A B t x slot slots T y none arg _ ih =>
    cases same with
    | @cons _ b _ bs mark read rest =>
      obtain ⟨k, position⟩ := b
      have off : slot.mark = false := by simp [Slot.mark, none 0]
      cases (mark.symm.trans off : k = false)
      refine .step arg (fun i e => ?_) (ih rest)
      obtain ⟨_, var⟩ := read i e
      rw [none 0] at var
      cases var

/-- **realisation of all source cases** in a program prefix. the typing of the clause comes from the
chain of the recursor, taken at names of undeclared members. those have no code, so the chain makes
no runtime call. -/
theorem ModelWorld.splits (world : ModelWorld P.sig R) (runs : P.Runs R)
    (ext : Extends U P.sig) : Splits U P.sig R := by
  intro Γ f F j M p ms hs ix s l m decl mem get dp dm dh di ds methods major
  have found := ext.families decl
  intro σ ρ env e sub supply er n u v ev
  simp only [eraseWith, decl, Option.bind_eq_bind, Option.bind_some] at er
  obtain ⟨se, es, rest⟩ := bindCode er
  obtain ⟨table, et, eq⟩ := bindCode rest
  cases eq
  have dp' : Judg P.sig [] (.fields (p.subst σ) (bound F.params) blank) := (dp.extend ext).subst sub
  have base : (fun n => ((p.spineSub blank) n).subst σ) = (p.subst σ).spineSub blank :=
    spineSub_subst' σ p dp.isSpine blank
  have di' : Judg P.sig [] (.fields (ix.subst σ) (bound M.indices)
      ((p.subst σ).spineSub blank)) := by
    have := (di.extend ext).subst sub
    simp only [Form.subst] at this
    rwa [base] at this
  have typedS : Typed P.sig (s.subst σ) (.data f j (p.subst σ) (ix.subst σ)) :=
    (ds.extend ext).subst sub
  have msub : (fun n => ((ms.spineSub (p.spineSub blank)) n).subst σ) =
      (ms.subst σ).spineSub ((p.subst σ).spineSub blank) := by
    rw [spineSub_subst' σ ms dm.isSpine, base]
  have dms : Judg P.sig [] (.fields (ms.subst σ) (motiveTele f F l 0 F.members)
      ((p.subst σ).spineSub blank)) := by
    have := (dm.extend ext).subst sub
    simp only [Form.subst] at this
    rwa [base] at this
  have dhs : Judg P.sig [] (.fields (hs.subst σ) (methodTele f F)
      ((ms.subst σ).spineSub ((p.subst σ).spineSub blank))) := by
    have := (dh.extend ext).subst sub
    simp only [Form.subst] at this
    rwa [msub] at this
  have casesAt : CasesAt P.sig R f F l (p.subst σ) (ms.subst σ) (hs.subst σ) (p.subst σ)
      (ms.subst σ) (hs.subst σ) :=
    ⟨Interprets.fields world.model dp', Interprets.fields world.model dms,
      Interprets.fields world.model dhs⟩
  have rel := world.rel found mem dp' di' (Interprets.term world.model typedS)
  let names : Nat → Name := fun i => recName f (F.members.length + i)
  have absent : ∀ i, R.globals (names i) = none := by
    intro i
    rw [runs.recursors, found]
    simp
  have dead : Branches P.sig R f F (p.subst σ) (ms.subst σ) (hs.subst σ) names [] := by
    intro j M c C a xs t env v _ _ _ _ _ call
    obtain ⟨_, ⟨_, _, run⟩, _⟩ := call.applied
    cases run with
    | glob here _ => rw [absent] at here; cases here
  have chk := world.sig.checked.family found
  cases ev with
  | caseLit scr _ _ =>
    have data := (world.data found mem dp' di').mp (major sub supply es _ _ _ scr)
    cases data
  | caseCon scr sel body =>
    have data := (world.data found mem dp' di').mp (major sub supply es _ _ _ scr)
    cases data with
    | @value _ _ _ c C _ p₁ a₁ fields mem' ctor red reals =>
      rw [mem] at mem'
      cases mem'
      cases rel with
      | @value j' ix' a' b' c' C' M' q₁ b₁ q₂ b₂ memR ctorR pe pe' redR redR' fr sp sp' =>
        rw [mem] at memR
        cases memR
        have value₂ := Steps.unique P.sig redR.1 (v := .con f j c' q₂ b₂) trivial trivial redR'.1
        injection value₂ with _ _ _ hp₂ ha₂
        subst hp₂ ha₂
        have value := Steps.unique P.sig red.1 (v := .con f j c' q₁ b₁) trivial trivial redR.1
        injection value with _ _ hc hp ha
        subst hc hp ha
        rw [ctor] at ctorR
        cases ctorR
        have targets : ∀ m, (∃ k ds ix, Arg.recursive k ds m ix ∈ C.args) →
            ∃ N, F.members[m]? = some N := by
          rintro n ⟨b, ds, ix, slot⟩
          cases chk with
          | intro valid _ _ _ _ =>
            exact ⟨_, List.getElem?_eq_getElem (valid M (List.mem_of_getElem? mem) C
              (List.mem_of_getElem? ctor) b ds n ix slot)⟩
        obtain ⟨xs, rfl, ready⟩ := reals.calls world found casesAt dead targets fr
        have args := ready.typed (Δ := []) rfl (Parameters.above casesAt.params)
        obtain ⟨t', gt, tt, _, back⟩ := ready.back world found casesAt mem ctor
          (world.conEqual found mem ctor dp' args pe sp red) sp
        obtain ⟨n, t, count, bs, slot, gm, strip, code⟩ := select_clause dh.isSpine et sel
        rw [Family.clauses, List.getElem?_map] at slot
        obtain ⟨⟨j₀, c₀, C₀⟩, here, eq⟩ := Option.map_eq_some_iff.1 slot
        dsimp only at eq
        split at eq
        case isFalse => cases eq
        case isTrue same =>
          subst same
          simp only [Option.some.injEq, Prod.mk.injEq] at eq
          obtain ⟨label, rfl, rfl⟩ := eq
          obtain ⟨_, _, rfl⟩ := tag_inj label
          obtain ⟨M₀, m₀, k₀, rfl⟩ := Family.constructorAt here
          rw [mem] at m₀; cases m₀
          rw [ctor] at k₀; cases k₀
          have gs := get_subst σ hs _ t gm
          rw [gt] at gs
          cases gs
          have size := ready.lengths.1
          have feed := (ready.method world found casesAt mem ctor args (t.subst σ)).entered
            (size ▸ clause_aligned names 0 C.args) env
          have entry : (methodTele f F)[F.methodIndex j₀ c₀]? =
              some ⟨true, methodType f F j₀ c₀ C, false⟩ := by
            rw [methodTele, List.getElem?_map, Family.methodAt mem ctor]; rfl
          have clause : RealClause U P.sig R Γ t _ := methods (by
            intro e h
            obtain ⟨⟨_, _, _⟩, _, rfl⟩ := List.mem_map.mp h
            rfl) gm entry
          have under : Supplies P.sig R Γ σ (ρ.under (retained C.args)) ((pack xs).extend env) :=
            supply.under (size ▸ pack_extra env xs)
          have path : TypePath P.sig ((methodType f F j₀ c₀ C).subst
              ((ms.subst σ).spineSub ((p.subst σ).spineSub blank)))
              (((methodType f F j₀ c₀ C).subst (ms.spineSub (p.spineSub blank))).subst σ) := by
            rw [Tm.subst_subst, msub]; exact .refl
          have real := clause sub under feed path (.reflexive tt) strip code _ _ _ body
          have out := back real
          rw [resultAt_subst σ get di.isSpine]
          have elim := ((Judg.elim decl mem get dp dm dh di ds).extend ext).subst sub
          have split := ((Judg.split decl mem get dp dm dh di ds).extend ext).subst sub
          simp only [Form.subst] at elim split
          rw [resultAt_subst σ get di.isSpine] at elim split
          exact out.equal world.model (.symm (.splitElim split elim))

end LambdaP.Full
