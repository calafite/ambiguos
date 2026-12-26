/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RuntimeBranches
import LambdaP.Full.RealChildren

/-!
# closures of recursion hypotheses

the call generated for a recursive field with binders is an abstraction over the retained domains
which calls the recursor on the child applied to its arguments. this file proves that such a
closure realises the recursion hypothesis of the kernel, given that the recursor is realised at
every child it reaches.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {env env' : Val} {v w y : Val} {e : Expr} {zs ws : List Val}

/-- the values and the arguments of an invocation are the closure applications of its function. -/
theorem Invoke.applied (h : Invoke R env e ws v) : ∃ u, RunsTo R env e u ∧ Applied R u ws v := by
  induction h with
  | done run => exact ⟨_, run, .nil⟩
  | more run _ ih =>
    obtain ⟨u, ⟨s, n, ev⟩, rest⟩ := ih
    exact ⟨_, run, .cons ev rest⟩

/-- pushing values on an environment extends it by that many entries. -/
theorem Extra.pushAll (env : Val) (zs : List Val) : Extra env zs.length (pushAll env zs) := by
  induction zs generalizing env with
  | nil => exact .nil
  | cons z zs ih =>
    have next := (Extra.cons z (.nil (env := env))).append (ih (.pair z env))
    rw [Nat.add_comm] at next
    exact next

/-- **the generated call of a recursive field is an application of the child to its arguments.**
under the arguments the branch environment is extended; the call evaluates the child at the
runtime arguments and then calls the recursor on the result. -/
theorem Invoke.leaf {names : Nat → Name} {xs fixed : List Val} {label n i j k : Nat}
    {env₀ : Val} (ext : Extra (branchEnv fixed label (pack xs)) n env₀) (get : xs[i]? = some w)
    (size : zs.length = k)
    (run : RunsTo R (pushAll env₀ zs) (.app (applyVars (.glob (names j))
      (n + k + xs.length + 1) fixed.length) (applyVars (.var (i + (n + k))) 0 k)) v) :
    ∃ y, Applied R w zs y ∧ Invoke R (pushAll env₀ zs) (.glob (names j)) (fixed ++ [y]) v := by
  subst size
  have more := ext.append (Extra.pushAll env₀ zs)
  have app : Invoke R (pushAll env₀ zs) (.app (applyVars (.glob (names j))
      (n + zs.length + xs.length + 1) fixed.length) (applyVars (.var (i + (n + zs.length))) 0
        zs.length)) [] v := .done run
  obtain ⟨y, major, call⟩ := app.app
  have head : Invoke R (pushAll env₀ zs) (.glob (names j)) (fixed ++ [y]) v := by
    apply call.vars
    intro k z g
    rw [show n + zs.length + xs.length + 1 + (fixed.length - 1 - k) =
      xs.length + 1 + (fixed.length - 1 - k) + (n + zs.length) by omega, more.look]
    exact branch_fixed xs label g
  have applied : Invoke R (pushAll env₀ zs) (.var (i + (n + zs.length))) (zs ++ []) y := by
    apply Invoke.vars (Invoke.done major)
    intro k z g
    rw [Nat.zero_add]
    exact pushAll_look g env₀
  obtain ⟨u, found, steps⟩ := applied.applied
  have eq := found.var
  rw [more.look, show (branchEnv fixed label (pack xs)).look i = some w from pack_field _ get] at eq
  cases eq
  exact ⟨y, by simpa using steps, head⟩

/-- **the closure of a hypothesis realises the product over its domains.** the codomain is the
instance of a term `K` under the binders, and the leaf says that the body realises the result at
every tuple of realised arguments. a retained domain is one closure; an omitted one runs nothing. -/
theorem Real.lamsClosure (model : Interprets S S R) (K : Tm) (E : Expr) :
    ∀ (ds : List (Bool × Tm)) {b : Sub} {g : Tm} {env : Val},
      Typed S g (pis (substTele b 0 ds) (K.subst (Sub.upN ds.length b))) →
      (∀ {s ws c}, RealArgs S R ds b s ws c →
        Realises R (pushAll env ws) E (Real S R (K.subst c) (apps g (ds.map Prod.fst) s))) →
      Realises R env (abstractions (ds.filter Prod.fst).length E)
        (Real S R (pis (substTele b 0 ds) (K.subst (Sub.upN ds.length b))) g) := by
  intro ds
  induction ds with
  | nil =>
    intro b g env _ leaf
    exact leaf .nil
  | cons head rest ih =>
    obtain ⟨k, A⟩ := head
    intro b g env tg leaf
    have shape : pis (substTele b 0 ((k, A) :: rest))
        (K.subst (Sub.upN ((k, A) :: rest).length b)) =
        .pi k (A.subst b) (pis (substTele b 1 rest) (K.subst (Sub.upN (1 + rest.length) b))) := by
      rw [List.length_cons, show rest.length + 1 = 1 + rest.length by omega]
      rfl
    rw [shape] at tg ⊢
    have ft := Interprets.term model tg
    cases k with
    | true =>
      simp only [List.filter_cons, ↓reduceIte, List.length_cons]
      intro steps unfoldings value ev
      cases ev
      apply Real.closure ft
      intro a w arg input
      have tz : Typed S (.app true g a) (pis (substTele (Sub.cons a b) 0 rest)
          (K.subst (Sub.upN rest.length (Sub.cons a b)))) := by
        rw [← pis_inst]; exact .app tg arg.checked.left
      have out := ih tz (fun {s ws c} args => leaf (.keep arg input args))
      rw [pis_inst]
      exact out
    | false =>
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      intro steps unfoldings value ev
      apply Real.erased ft
      intro a arg
      have tz : Typed S (.app false g a) (pis (substTele (Sub.cons a b) 0 rest)
          (K.subst (Sub.upN rest.length (Sub.cons a b)))) := by
        rw [← pis_inst]; exact .app tg arg.checked.left
      have out := ih tz (fun {s ws c} args => leaf (.drop arg args)) steps unfoldings value ev
      rw [pis_inst]
      exact out

/-- a related telescope of arguments over the declared domains is one over the instantiated
domains, when the bases of both agree with the instantiation. -/
theorem Tele.toInstance {Φ : Tm → Sem} (l : Sub) (ds : List (Bool × Tm)) :
    ∀ (t : Nat) {b b₂ b' b₂' : Sub} {z z' c₂ c₂'},
      (∀ A : Tm, (A.subst (Sub.upN t l)).subst b = A.subst b₂) →
      (∀ A : Tm, (A.subst (Sub.upN t l)).subst b' = A.subst b₂') →
      Tele S Φ (ds.map Prod.snd) b₂ b₂' z z' c₂ c₂' →
      ∃ c c', Tele S Φ ((substTele l t ds).map Prod.snd) b b' z z' c c' := by
  induction ds with
  | nil =>
    intro t b b₂ b' b₂' z z' c₂ c₂' _ _ w
    cases w
    exact ⟨b, b', .nil⟩
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro t b b₂ b' b₂' z z' c₂ c₂' hb hb' w
    simp only [List.map_cons] at w
    cases w with
    | cons e rest =>
      rename_i x y s s'
      obtain ⟨c, c', w'⟩ := ih (t + 1) (b := Sub.cons x b) (b₂ := Sub.cons x b₂)
        (b' := Sub.cons y b') (b₂' := Sub.cons y b₂') (subst_up_cons x hb) (subst_up_cons y hb')
        rest
      refine ⟨c, c', ?_⟩
      simp only [substTele, List.map_cons]
      refine .cons ?_ w'
      rw [hb A]
      exact e

variable {F : Family} {f j' lv : Nat} {p ms hs motive x ix : Tm} {l : Sub}
  {ds : List (Bool × Tm)}

/-- the closed type of the recursion hypothesis is a product over the instantiated domains whose
codomain is an instance of a term under the binders. -/
theorem hypType_eq (hmot : motive.Scoped 0) (cx : x.Scoped 0) (hix : ix.IsSpine) :
    hypType motive x ix l ds = pis (substTele l 0 ds)
      ((Tm.app true (apps motive [] ix)
        (apps x (ds.map Prod.fst) (varSpine ds.length 0))).subst (Sub.upN ds.length l)) := by
  unfold hypType
  congr 1
  simp only [Tm.subst]
  rw [apps_subst _ _ hix, apps_subst _ _ (vars_spine _ _), closed_subst hmot, closed_subst cx,
    closed_rename cx, varSpine_subst l ds.length ds.length (Nat.le_refl _)]

/-- the result type of the recursion hypothesis at a spine of arguments. -/
theorem hypResult {s : Tm} (get : ms.get j' = some motive) (hmot : motive.Scoped 0)
    (cx : x.Scoped 0) (hix : ix.IsSpine) (ssp : s.IsSpine) (slen : s.length = ds.length) :
    (Tm.app true (apps motive [] ix)
      (apps x (ds.map Prod.fst) (varSpine ds.length 0))).subst (s.spineSub l) =
      resultAt ms j' (ix.subst (s.spineSub l)) (apps x (ds.map Prod.fst) s) := by
  have vs : (varSpine ds.length 0).subst (s.spineSub l) = s := by
    rw [← slen]; exact Tm.spine_vars ssp l
  simp only [Tm.subst]
  rw [apps_subst _ _ hix, apps_subst _ _ (vars_spine _ _), closed_subst hmot, closed_subst cx, vs]
  unfold resultAt
  rw [get]
  rfl

/-- **a call which realises the recursor at every child realises the recursion hypothesis.** the
body of the abstraction over the retained domains realises the eliminator at the child applied to
the arguments; the product over the domains is the type of the hypothesis. -/
theorem Presentation.hypReal (world : ModelWorld S R) (d : Presentation S R f F)
    (h : CasesAt S R f F lv p ms hs p ms hs) {M : Member} {C : Ctor} {before after : List Arg}
    {k : Bool} {N : Member} (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) (get : ms.get j' = some motive)
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) l l)
    (hx : Typed S x (childType f p ds j' ix l)) {env : Val} {E : Expr}
    (call : ∀ {s ws c}, RealArgs S R ds l s ws c → ∀ {steps u y},
      Eval R (pushAll env ws) E steps u y →
      Real S R (resultAt ms j' (ix.subst c) (apps x (ds.map Prod.fst) s))
        (.elim f j' p ms hs (ix.subst c) (apps x (ds.map Prod.fst) s)) y) :
    Realises R env (abstractions (ds.filter Prod.fst).length E)
      (Real S R (hypType motive x ix l ds) (hypLam f p ms hs l ds j' ix x)) := by
  have hp := h.params.first.1
  have hm := h.motives.first.1
  have hh := h.methods.first.1
  have cp : p.Scoped 0 := hp.fields_scoped
  have cm : ms.Scoped 0 := hm.fields_scoped
  have ch : hs.Scoped 0 := hh.fields_scoped
  have hmot : motive.Scoped 0 := Tm.get_scoped cm get
  have cx : x.Scoped 0 := hx.scoped
  have hix : ix.IsSpine := (d.check.indexShape (IndexUse.child inM inC shape mj)).1
  obtain ⟨valid, ty, body⟩ := d.hypBody inM inC shape mj hp hm hh get loc hx
  have typed := d.hypTyped inM inC shape mj hp hm hh get loc hx
  have typed' : Typed S (hypLam f p ms hs l ds j' ix x) (hypType motive x ix l ds) := typed
  rw [hypType_eq hmot cx hix] at typed' ⊢
  refine Real.lamsClosure world.model _ E ds typed' ?_
  intro s ws c args steps unfoldings y ev
  obtain ⟨ssp, slen, rfl⟩ := args.shape
  have res := call args ev
  obtain ⟨c₁, c₂, tele⟩ := Tele.toInstance l ds 0 (b := Tm.var) (b₂ := l) (b' := Tm.var)
    (b₂' := l) (fun A => Tm.subst_var _) (fun A => Tm.subst_var _) args.tele
  have eL := Judg.lams_apps_equal (σ := Tm.var) valid ty body
    (SubTyped.empty (σ := Tm.var) (Γ := []))
    tele.fields
  have chain := subst_chain l s 0 (b := Tm.var) (b₂ := l) (fun A => Tm.subst_var _) ssp
  have vs : (varSpine ds.length 0).subst (s.spineSub Tm.var) = s := by
    rw [← slen]; exact Tm.spine_vars ssp _
  have hA : (Tm.app true (apps motive [] (ix.subst (Sub.upN ds.length l)))
      (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))).subst
        (s.spineSub Tm.var) =
      resultAt ms j' (ix.subst (s.spineSub l)) (apps x (ds.map Prod.fst) s) := by
    have c := chain ix
    rw [Nat.zero_add, slen] at c
    simp only [Tm.subst]
    rw [apps_subst _ _ (hix.subst _), apps_subst _ _ (vars_spine _ _), closed_subst hmot, c,
      closed_rename cx, closed_subst cx, vs]
    unfold resultAt
    rw [get]
    rfl
  simp only [Tm.subst_var, substTele_fst] at eL
  rw [hypReduct f j' p ms hs ix x l ds ssp slen cp cm ch cx, hA] at eL
  rw [hypResult get hmot cx hix ssp slen, hypLam_eq f p ms hs l ds j' ix x cp cm ch]
  exact res.equal world.model (.symm eL)

end LambdaP.Full
