/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealFixed

/-!
# structural definitions realise their kernel bodies
-/

namespace LambdaP.Full

variable {P : Program} {U : Signature} {R : Runtime} {B : Block}
  {F : Family} {j : Nat} {M : Member} {T : Tm} {bs : List Expr}

/-- the erased abstractions over the indices of a member, closed over the block parameters. -/
def Block.indexBinders (B : Block) (M : Member) : List (Bool × Tm) :=
  substTele (B.params.spineSub blank) 0 (M.indices.map fun t => (false, t))

/-- instantiating a telescope keeps the marks. -/
theorem substTele_marks (σ : Sub) (t : Nat) (ds : List (Bool × Tm)) :
    (substTele σ t ds).map Prod.fst = ds.map Prod.fst := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => obtain ⟨k, A⟩ := d; simp [substTele, ih]

/-- every abstraction over an index is erased. -/
theorem Block.indexBinders_erased (B : Block) (M : Member) :
    ∀ d ∈ B.indexBinders M, d.1 = false := by
  intro d h
  have mem : d.1 ∈ (B.indexBinders M).map Prod.fst := List.mem_map_of_mem h
  rw [Block.indexBinders, substTele_marks] at mem
  obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
  obtain ⟨y, _, eq'⟩ := List.mem_map.mp ‹x ∈ _›
  rw [← eq]; exact eq'.symm ▸ rfl

/-- there is one abstraction for each index. -/
theorem Block.indexBinders_length (B : Block) (M : Member) :
    (B.indexBinders M).length = M.indices.length := by
  have := congrArg List.length (substTele_marks (B.params.spineSub blank) 0
    (M.indices.map fun t => (false, t)))
  simpa [Block.indexBinders] using this

/-- the terminal abstraction of a structural block: the major premise, over the indices. -/
def Block.last (B : Block) (j : Nat) (M : Member) : Tm :=
  .lam true (.data B.family j (B.params.rename (· + M.indices.length)) (varSpine M.indices.length 0))
    (.elim B.family j (B.params.rename (· + (M.indices.length + 1)))
      (B.motives.rename (· + (M.indices.length + 1)))
      (B.methods.rename (· + (M.indices.length + 1))) (varSpine M.indices.length 1) (.var 0))

/-- abstractions compose. -/
theorem lams_append (ds es : List (Bool × Tm)) (t : Tm) :
    lams (ds ++ es) t = lams ds (lams es t) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => obtain ⟨k, A⟩ := d; simp [lams, ih]

/-- the kernel term is the fixed abstractions, the erased index abstractions and the last one. -/
theorem Block.kernel_eq (B : Block) (j : Nat) (M : Member) :
    B.kernel j M = lams (B.fixed ++ B.indexBinders M) (B.last j M) := by
  rw [lams_append]
  rfl

/-- running the dispatch of a member, the indices of the major premise are the erased binders. -/
theorem varSpine_cons_subst (x : Tm) (σ : Sub) : ∀ n : Nat,
    (varSpine n 1).subst (Sub.cons x σ) = (varSpine n 0).subst σ := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : Sub.cons x σ (1 + n) = σ n := by rw [Nat.add_comm 1 n]; rfl
    rw [varSpine, varSpine, Tm.subst, Tm.subst, ih, e, Nat.zero_add]
    rfl

/-- the major premise of a structural block is realised by the case on
its runtime value. the induction on that value covers recursive calls. -/
theorem Block.Loaded.major (loaded : B.Loaded U R F)
    (world : RealWorld P R) (runs : P.Runs R) (ext : Extends U P.sig)
    (globals : Globals U P.sig R) (decl : U.families B.family = some F)
    (mem : F.members[j]? = some M)
    (code : R.globals (B.names j) = some (abstractions (B.arity+1) (B.dispatch j bs))) :
    AfterFixed U P.sig R (B.last j M) (.lam (B.dispatch j bs)) (B.outerBy M.indices.length)
      B.arity := by
  intro Γ σ T fixed len d sub supply _ _ _ ev
  cases ev
  unfold Block.last at d ⊢
  obtain ⟨i, n, E, dom, cod, term, path⟩ := d.lambdaView ext sub
  have found := ext.families decl
  have fn := Interprets.term world.model (((Judg.lam (k := true) dom cod term).extend ext).subst sub)
  apply path.real world.model
  apply Real.closure fn
  intro x w arg input s u v run
  have more := sub.cons arg.checked.left
  obtain ⟨l, m, M', mem', get, dp, dm, dh, di, change⟩ := term.elimView decl ext more
  rw [mem] at mem'
  cases mem'
  let τ := Sub.cons x σ
  let k := M.indices.length
  have pe : (B.params.rename (· + (k + 1))).subst τ = (B.params.rename (· + k)).subst σ := by
    rw [Tm.subst_rename, Tm.subst_rename]; rfl
  have dp' : Judg P.sig [] (.fields ((B.params.rename (· + (k + 1))).subst τ) (bound F.params)
      blank) := (dp.extend ext).subst more
  have base : (fun n => (((B.params.rename (· + (k + 1))).spineSub blank) n).subst τ) =
      ((B.params.rename (· + (k + 1))).subst τ).spineSub blank :=
    spineSub_subst' τ _ dp.isSpine blank
  have di' : Judg P.sig [] (.fields ((varSpine k 1).subst τ) (bound M.indices)
      (((B.params.rename (· + (k + 1))).subst τ).spineSub blank)) := by
    have := (di.extend ext).subst more
    simp only [Form.subst] at this
    rwa [base] at this
  have msub : (fun n => (((B.motives.rename (· + (k + 1))).spineSub
      ((B.params.rename (· + (k + 1))).spineSub blank)) n).subst τ) =
      ((B.motives.rename (· + (k + 1))).subst τ).spineSub
        (((B.params.rename (· + (k + 1))).subst τ).spineSub blank) := by
    rw [spineSub_subst' τ _ dm.isSpine, base]
  have dms : Judg P.sig [] (.fields ((B.motives.rename (· + (k + 1))).subst τ)
      (motiveTele B.family F l 0 F.members)
      (((B.params.rename (· + (k + 1))).subst τ).spineSub blank)) := by
    have := (dm.extend ext).subst more
    simp only [Form.subst] at this
    rwa [base] at this
  have dhs : Judg P.sig [] (.fields ((B.methods.rename (· + (k + 1))).subst τ)
      (methodTele B.family F) (((B.motives.rename (· + (k + 1))).subst τ).spineSub
        (((B.params.rename (· + (k + 1))).subst τ).spineSub blank))) := by
    have := (dh.extend ext).subst more
    simp only [Form.subst] at this
    rwa [msub] at this
  have h : CasesAt P.sig R B.family F l ((B.params.rename (· + (k + 1))).subst τ)
      ((B.motives.rename (· + (k + 1))).subst τ) ((B.methods.rename (· + (k + 1))).subst τ)
      ((B.params.rename (· + (k + 1))).subst τ) ((B.motives.rename (· + (k + 1))).subst τ)
      ((B.methods.rename (· + (k + 1))).subst τ) :=
    ⟨Interprets.fields world.model dp', Interprets.fields world.model dms,
      Interprets.fields world.model dhs⟩
  have input' : Real P.sig R (.data B.family j ((B.params.rename (· + (k + 1))).subst τ)
      ((varSpine k 1).subst τ)) x w := by
    rw [pe, varSpine_cons_subst]; exact input
  have tx : Typed P.sig x (.data B.family j ((B.params.rename (· + (k + 1))).subst τ)
      ((varSpine k 1).subst τ)) := by
    rw [pe, varSpine_cons_subst]; exact arg.checked.left
  have data := (world.data found mem dp' di').mp input'
  have rel := world.rel found mem dp' di' (Interprets.term world.model tx)
  have supply' : Supplies P.sig R (Tm.data B.family j (B.params.rename (· + k)) (varSpine k 0) :: Γ) τ (B.outerBy (k + 1)) (pushAll .nil fixed) := by
    rw [← Block.outerBy_succ]; exact supply.drop x _
  have works := data.calls world.toModelWorld found h
    (loaded.branches world runs ext globals k len more supply' dm.isSpine dp.isSpine dh) rel
  have r : RunsTo R (pushAll .nil (fixed ++ [w])) (B.dispatch j bs) v := by
    rw [pushAll, List.foldl_append]
    exact ⟨_, _, run⟩
  have call := r.binders
  rw [List.length_append, List.length_singleton, len] at call
  have out := works.2 (call.name (env := .nil) code)
  have out' : Real P.sig R ((Tm.app true (apps m [] (varSpine k 1)) (Tm.var 0)).subst τ)
      ((Tm.elim B.family j (B.params.rename (· + (k + 1))) (B.motives.rename (· + (k + 1)))
        (B.methods.rename (· + (k + 1))) (varSpine k 1) (Tm.var 0)).subst τ) v := by
    rw [resultAt_subst τ get di.isSpine]
    exact out
  apply Real.beta _ world.model sub (dom.extend ext) (cod.extend ext) (term.extend ext) arg.checked.left
  apply change.real world.model
  exact out'

/-- the layout after erased binders is the shifted layout. -/
theorem foldl_push_erased (ds : List (Bool × Tm)) (all : ∀ d ∈ ds, d.1 = false)
    (B : Block) (k : Nat) :
    ds.foldl (fun layout d => layout.push d.1) (B.outerBy k) = B.outerBy (k + ds.length) := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons, all d (List.mem_cons_self ..), Block.outerBy_succ,
      ih (fun e h => all e (List.mem_cons_of_mem _ h)), List.length_cons, Nat.add_assoc,
      Nat.add_comm 1]

/-- a runtime entry of a checked block realises its declared kernel term. -/
theorem Block.Loaded.member (loaded : B.Loaded U R F)
    (world : RealWorld P R) (runs : P.Runs R) (ext : Extends U P.sig)
    (globals : Globals U P.sig R) (decl : U.families B.family = some F)
    (mem : F.members[j]? = some M) (d : Typed U (B.kernel j M) T) (env : Val) :
    Realises R env (.glob (B.names j)) (Real P.sig R T (B.kernel j M)) := by
  obtain ⟨bs, code, _⟩ := loaded.table mem
  rw [Block.kernel_eq] at d ⊢
  have after : AfterFixed U P.sig R (B.last j M) (.lam (B.dispatch j bs))
      (B.outerBy M.indices.length) (B.fixed.filter Prod.fst).length := loaded.major world runs ext globals decl mem code
  have erased := B.indexBinders_erased M
  have filterNil : ((B.indexBinders M).filter Prod.fst) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d h; simp [erased d h]
  have test := d.fixedBinders (e := .lam (B.dispatch j bs)) (σ := Tm.var) (ρ := fun _ _ => none)
    (fixed := []) ext world.model .empty (fun lookup => by cases lookup)
    (by
      rw [List.foldl_append, List.filter_append, filterNil, List.append_nil, List.length_nil,
        Nat.zero_add]
      have outer : B.fixed.foldl (fun (layout : Layout) d => layout.push d.1) (fun _ _ => none) =
          B.outerBy 0 := by
        funext i k; simp [Block.outerBy, Block.outer]
      rw [outer, foldl_push_erased _ erased, Nat.zero_add, Block.indexBinders_length]
      exact @after)
  simp only [Tm.subst_var] at test
  intro n u v ev
  cases ev with
  | glob body run =>
    rw [code] at body
    cases body
    have same : ∀ (n : Nat) (e : Expr), abstractions (n+1) e = abstractions n (.lam e) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro e; exact congrArg Expr.lam (ih e)
    rw [same] at run
    rw [List.filter_append, filterNil, List.append_nil] at test
    exact test _ _ _ run

end LambdaP.Full
