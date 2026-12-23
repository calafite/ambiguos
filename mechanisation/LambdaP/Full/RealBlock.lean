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

/-- the terminal abstraction of a plain structural block. -/
def Block.last (B : Block) (j : Nat) : Tm :=
  .lam true (.data B.family j B.params .nil)
    (.elim B.family j B.params.shift B.motives.shift B.methods.shift .nil (.var 0))

/-- the plain members have no index abstractions. -/
theorem Block.kernel_plain (empty : M.indices = []) :
    B.kernel j M = lams B.fixed (B.last j) := by
  simp only [Block.kernel, empty, List.length_nil, Nat.add_zero, Tm.rename_id,
    List.map_nil, substTele, varSpine, lams]
  rfl

/-- the major premise of a structural block is realised by the case on
its runtime value. the induction on that value covers recursive calls. -/
theorem Block.Loaded.major (loaded : B.Loaded U R F)
    (world : PlainWorld P.sig R) (runs : P.Runs R) (ext : Extends U P.sig)
    (globals : Globals U P.sig R) (decl : U.families B.family = some F)
    (mem : F.members[j]? = some M)
    (code : R.globals (B.names j) = some (abstractions (B.arity+1) (B.dispatch j bs))) :
    AfterFixed U P.sig R (B.last j) (.lam (B.dispatch j bs)) B.outer B.arity := by
  intro Γ σ T fixed len d sub supply _ _ _ ev
  cases ev
  unfold Block.last at d ⊢
  obtain ⟨i, n, E, dom, cod, term, path⟩ := d.lambdaView ext sub
  have found := ext.families decl
  have empty := (world.plain B.family F found).1
  have fn := Interprets.term world.model (((Judg.lam (k := true) dom cod term).extend ext).subst sub)
  apply path.real world.model
  apply Real.closure fn
  intro x w arg input s u v run
  have more := sub.cons arg.checked.left
  obtain ⟨l, m, get, dp, dm, dh, change⟩ := term.elimView decl ext more
  rw [empty] at dp
  have ep : B.params = .nil := by
    have eq := dp.fields_nil
    generalize B.params = p at eq ⊢
    cases p <;> cases eq
    rfl
  have pars : B.params.shift = .nil := by rw [ep]; rfl
  rw [pars] at dm dh
  have dms := (dm.extend ext).subst more
  have dhs := (dh.extend ext).subst more
  simp only [Form.subst, Tm.spineSub, blank, Tm.subst, spineSub_subst' _ _ dm.isSpine] at dms dhs
  let τ := Sub.cons x σ
  have h : CasesAt P.sig R B.family F l .nil (B.motives.shift.subst τ) (B.methods.shift.subst τ)
      .nil (B.motives.shift.subst τ) (B.methods.shift.subst τ) :=
    ⟨by rw [empty]; exact .nil, Interprets.fields world.model dms, Interprets.fields world.model dhs⟩
  rw [ep] at input
  have data := (world.data found mem).mp input
  have works := data.calls world found h
    (loaded.branches world runs ext globals found len more (supply.drop x _) dm.isSpine dh) rfl
  have r : RunsTo R (pushAll .nil (fixed ++ [w])) (B.dispatch j bs) v := by
    rw [pushAll, List.foldl_append]
    exact ⟨_, _, run⟩
  have call := r.binders
  rw [List.length_append, List.length_singleton, len] at call
  have out := works.2 (call.name (env := .nil) code)
  rw [resultAt, get_subst τ _ _ _ get] at out
  apply Real.beta _ world.model sub (dom.extend ext) (cod.extend ext) (term.extend ext) arg.checked.left
  apply change.real world.model
  rw [pars]
  exact out

/-- a runtime entry of a checked block realises its declared kernel term. -/
theorem Block.Loaded.member (loaded : B.Loaded U R F)
    (world : PlainWorld P.sig R) (runs : P.Runs R) (ext : Extends U P.sig)
    (globals : Globals U P.sig R) (decl : U.families B.family = some F)
    (mem : F.members[j]? = some M) (d : Typed U (B.kernel j M) T) (env : Val) :
    Realises R env (.glob (B.names j)) (Real P.sig R T (B.kernel j M)) := by
  obtain ⟨bs, code, _⟩ := loaded.table mem
  have empty := ((world.plain B.family F (ext.families decl)).2 M (List.mem_of_getElem? mem)).1
  rw [Block.kernel_plain empty] at d ⊢
  have after : AfterFixed U P.sig R (B.last j) (.lam (B.dispatch j bs)) B.outer B.arity :=
    loaded.major world runs ext globals decl mem code
  have test := d.fixedBinders (e := .lam (B.dispatch j bs)) (σ := Tm.var) (ρ := fun _ _ => none) (fixed := [])
    ext world.model .empty (fun lookup => by cases lookup)
    (by rw [List.length_nil, Nat.zero_add]; exact after)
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
    exact test _ _ _ run

end LambdaP.Full
