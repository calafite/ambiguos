/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealSpines
import LambdaP.Full.BinderSubst

/-!
# functions into a family and their closures

a recursive field with binders is a function from a marked telescope into a member of the family.
its runtime value is a closure for each retained binder, and the model records, for every realised
argument, the value of the application. this file relates that record to the realisation of the
function at its product type, in both directions, and states the chains of arguments and closure
applications which the calls of a recursor follow.
-/

namespace LambdaP.Full

/-- realised arguments of a marked telescope at a closing substitution. each argument is related
to itself at its instantiated type, and a retained argument has its runtime value. the last index
is the substitution extended by all the arguments. -/
inductive RealArgs (S : Signature) (R : Runtime) :
    List (Bool × Tm) → Sub → Tm → List Val → Sub → Prop where
  | nil {b} : RealArgs S R [] b .nil [] b
  | keep {t rest b a w s ws c} : Related S R (t.subst b) a a → Real S R (t.subst b) a w →
      RealArgs S R rest (Sub.cons a b) s ws c → RealArgs S R ((true, t) :: rest) b (.cons a s) (w :: ws) c
  | drop {t rest b a s ws c} : Related S R (t.subst b) a a →
      RealArgs S R rest (Sub.cons a b) s ws c → RealArgs S R ((false, t) :: rest) b (.cons a s) ws c

variable {S : Signature} {R : Runtime} {F : Family} {f j : Nat} {p ix : Tm} {b : Sub}
  {ds : List (Bool × Tm)}

/-- successive application of a closure value to runtime arguments. -/
inductive Applied (R : Runtime) : Val → List Val → Val → Prop where
  | nil {v} : Applied R v [] v
  | cons {closed body w ws steps unfoldings value result} :
      Eval R (.pair w closed) body steps unfoldings value → Applied R value ws result →
      Applied R (.clos closed body) (w :: ws) result

/-- the kernel arguments of realised arguments form a spine of the length of the telescope, and
the extended substitution is the one the spine denotes. -/
theorem RealArgs.shape {s : Tm} {ws : List Val} {c : Sub} (h : RealArgs S R ds b s ws c) :
    s.IsSpine ∧ s.length = ds.length ∧ c = s.spineSub b := by
  induction h with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | keep _ _ _ ih => exact ⟨ih.1, by simp [Tm.length, ih.2.1], ih.2.2⟩
  | drop _ _ ih => exact ⟨ih.1, by simp [Tm.length, ih.2.1], ih.2.2⟩

/-- there is one runtime value for each retained domain. -/
theorem RealArgs.runtime {s : Tm} {ws : List Val} {c : Sub} (h : RealArgs S R ds b s ws c) :
    ws.length = (ds.filter Prod.fst).length := by
  induction h with
  | nil => rfl
  | keep _ _ _ ih => simp [ih]
  | drop _ _ ih => simp [ih]

/-- realised arguments are related arguments along the telescope. -/
theorem RealArgs.tele {s : Tm} {ws : List Val} {c : Sub} (h : RealArgs S R ds b s ws c) :
    Tele S (meaningOf S R) (ds.map Prod.snd) b b s s c c := by
  induction h with
  | nil => exact .nil
  | keep rel _ _ ih => exact .cons rel.chosen ih
  | drop rel _ ih => exact .cons rel.chosen ih

/-- a retained product has a closure as realiser. -/
theorem Real.clos {A B f : Tm} {v : Val} (fn : Real S R (.pi true A B) f v)
    (ft : Related S R (.pi true A B) f f) : ∃ env body, v = .clos env body := by
  obtain ⟨_, _, m, _⟩ := ft
  unfold Real at fn
  rw [m.chosen] at fn
  cases m with
  | pi r dom left =>
    cases r.fixed trivial
    obtain ⟨env, body, same, _⟩ := fn
    exact ⟨env, body, same⟩
  | sort r | void r | litTy r | id r | data r => cases r.fixed trivial

/-- the model records the applications of a function realised by closures: applying the closure to
realised arguments gives a function value at the remaining domains. -/
theorem DataReal.applied {Φ : Tm → Sem} {p x : Tm} {v y : Val} {s : Tm}
    {ws : List Val} {c : Sub} (h : DataReal S R Φ f F p (.function ds b j ix x v))
    (args : RealArgs S R ds b s ws c) (run : Applied R v ws y) (meaning : Φ = meaningOf S R) :
    DataReal S R Φ f F p (.function [] c j ix (apps x (ds.map Prod.fst) s) y) := by
  subst meaning
  induction args generalizing x v with
  | nil => cases run; exact h
  | keep rel real _ ih =>
    cases h with
    | keptArg step =>
      cases run with
      | cons ev rest =>
        exact ih rest (step _ _ rel.chosen real _ _ _ ev)
  | drop rel _ ih =>
    cases h with
    | droppedArg step => exact ih run (step _ rel.chosen)

/-- a product over a telescope instantiated at a chain of arguments. -/
theorem pis_subst_chain (K : Tm) : ∀ (ds : List (Bool × Tm)) (t u : Nat) {σ β γ : Sub},
    (∀ n, ((Sub.upN t σ) n).subst (Sub.upN u β) = Sub.upN u γ n) →
    (pis (substTele σ t ds) (K.subst (Sub.upN (t + ds.length) σ))).subst (Sub.upN u β) =
      pis (substTele γ u ds) (K.subst (Sub.upN (u + ds.length) γ)) := by
  intro ds
  induction ds with
  | nil =>
    intro t u σ β γ h
    simp only [substTele, pis, List.length_nil, Nat.add_zero]
    rw [Tm.subst_subst]
    congr 1
    funext n
    exact h n
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro t u σ β γ h
    have lift : ∀ n, ((Sub.upN (t + 1) σ) n).subst (Sub.upN (u + 1) β) =
        Sub.upN (u + 1) γ n := by
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        show ((Sub.upN t σ n).shift).subst (Sub.up (Sub.upN u β)) = (Sub.upN u γ n).shift
        rw [Tm.shift_subst_up, h n]
    have next := ih (t + 1) (u + 1) lift
    simp only [substTele, pis, Tm.subst, List.length_cons]
    have entry : (A.subst (Sub.upN t σ)).subst (Sub.upN u β) = A.subst (Sub.upN u γ) := by
      rw [Tm.subst_subst]
      congr 1
      funext n
      exact h n
    rw [entry, show t + (ds.length + 1) = t + 1 + ds.length by omega,
      show u + (ds.length + 1) = u + 1 + ds.length by omega]
    exact congrArg (Tm.pi k _) next

/-- instantiating the codomain of an instantiated product by its first argument. -/
theorem pis_inst (K : Tm) (rest : List (Bool × Tm)) (β : Sub) (a : Tm) :
    (pis (substTele β 1 rest) (K.subst (Sub.upN (1 + rest.length) β))).inst a =
      pis (substTele (Sub.cons a β) 0 rest) (K.subst (Sub.upN rest.length (Sub.cons a β))) := by
  have := pis_subst_chain K rest 1 0 (σ := β) (β := Sub.cons a Tm.var) (γ := Sub.cons a β) (by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      show ((β n).shift).subst (Sub.cons a Tm.var) = β n
      rw [Tm.shift_subst_cons, Tm.subst_var])
  simpa only [Sub.upN, Nat.zero_add] using this

/-- a recursive field with domains has the product type over the instantiated domains, when the
parameters are closed. -/
theorem childType_pis (hp : p.Scoped 0) :
    childType f p ds j ix b =
      pis (substTele b 0 ds) ((Tm.data f j p ix).subst (Sub.upN ds.length b)) := by
  simp only [childType, Tm.subst, closed_rename hp, closed_subst hp]

/-- the first domain of a function type is the domain of a product. -/
theorem childType_cons (hp : p.Scoped 0) {k : Bool} {t : Tm} {rest : List (Bool × Tm)} :
    childType f p ((k, t) :: rest) j ix b =
      .pi k (t.subst b) (pis (substTele b 1 rest)
        ((Tm.data f j p ix).subst (Sub.upN (1 + rest.length) b))) := by
  rw [childType_pis hp, List.length_cons, show rest.length + 1 = 1 + rest.length by omega]
  rfl

/-- the codomain of a function type at the first argument is the function type at the rest. -/
theorem childType_inst (hp : p.Scoped 0) {rest : List (Bool × Tm)} {a : Tm} :
    (pis (substTele b 1 rest)
      ((Tm.data f j p ix).subst (Sub.upN (1 + rest.length) b))).inst a =
      childType f p rest j ix (Sub.cons a b) := by
  rw [pis_inst, childType_pis hp]

/-- a function without domains has the type of the member at the substituted indices. -/
theorem childType_empty : childType f p [] j ix b = .data f j p (ix.subst b) := by
  simp only [childType, pis, substTele, List.length_nil, Nat.add_zero, Tm.rename_id, Sub.upN]

/-- the chosen meaning of a member at typed parameters and indices tests runtime trees. -/
theorem ModelWorld.data (h : ModelWorld S R) (found : S.families f = some F)
    {M : Member} {a : Tm} {v : Val}
    (mem : F.members[j]? = some M) (dp : Judg S [] (.fields p (bound F.params) blank))
    (di : Judg S [] (.fields ix (bound M.indices) (p.spineSub blank))) :
    Real S R (.data f j p ix) a v ↔
      DataReal S R (meaningOf S R) f F p (.value j ix a v) := by
  obtain ⟨d⟩ := h.presentation found
  have ps : Parameters S R F p := Interprets.fields h.model dp
  have ixs : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix ix :=
    Interprets.fields h.model di
  unfold Real
  rw [(d.meaning mem ps ixs).chosen]
  rfl

/-- **a realised function into a member has the closure test of the model.** every realised
argument gives a realised function at the remaining domains, and a function without domains is a
realised member. -/
theorem Real.function (world : ModelWorld S R) (found : S.families f = some F)
    (dp : Judg S [] (.fields p (bound F.params) blank))
    (target : ∃ N, F.members[j]? = some N) :
    ∀ (ds : List (Bool × Tm)) {b : Sub} {x : Tm} {v : Val},
      Typed S x (childType f p ds j ix b) → Real S R (childType f p ds j ix b) x v →
        DataReal S R (meaningOf S R) f F p (.function ds b j ix x v) := by
  have hp : p.Scoped 0 := dp.fields_scoped
  obtain ⟨N, mem⟩ := target
  intro ds
  induction ds with
  | nil =>
    intro b x v tx real
    rw [childType_empty] at tx real
    obtain ⟨_, tyD⟩ := tx.regular world.sig .nil
    obtain ⟨_, di⟩ := tyD.dataInv found mem
    exact .child ((world.data found mem dp di).mp real)
  | cons head rest ih =>
    obtain ⟨k, t⟩ := head
    intro b x v tx real
    rw [childType_cons hp] at tx real
    have ft := Interprets.term world.model tx
    cases k with
    | true =>
      obtain ⟨env, body, rfl⟩ := real.clos ft
      refine .keptArg ?_
      intro z w el input steps unfoldings value ev
      have arg := Interprets.term world.model el.1
      have run := real.apply ft arg input steps unfoldings value ev
      rw [childType_inst hp] at run
      have tz : Typed S (.app true x z) (childType f p rest j ix (Sub.cons z b)) := by
        rw [← childType_inst hp]; exact .app tx el.1
      exact ih tz run
    | false =>
      refine .droppedArg ?_
      intro z el
      have arg := Interprets.term world.model el.1
      have run := real.skip ft arg
      rw [childType_inst hp] at run
      have tz : Typed S (.app false x z) (childType f p rest j ix (Sub.cons z b)) := by
        rw [← childType_inst hp]; exact .app tx el.1
      exact ih tz run

/-- what the induction on a function into a member proves. -/
def FunctionReal (S : Signature) (R : Runtime) (f : Nat) (p : Tm) : RealMode → Prop
  | .function ds b j ix x v => Typed S x (childType f p ds j ix b) →
      Real S R (childType f p ds j ix b) x v
  | _ => True

/-- **the closure test of the model gives the realisation of the function.** -/
theorem DataReal.function (world : ModelWorld S R) (found : S.families f = some F)
    (dp : Judg S [] (.fields p (bound F.params) blank)) {mode : RealMode}
    (h : DataReal S R (meaningOf S R) f F p mode) : FunctionReal S R f p mode := by
  have hp : p.Scoped 0 := dp.fields_scoped
  induction h with
  | value _ _ _ _ _ => trivial
  | done => trivial
  | kept _ _ _ _ => trivial
  | dropped _ _ _ => trivial
  | keptRec _ _ _ _ => trivial
  | droppedRec _ _ => trivial
  | @child b j indices x v data _ =>
    intro tx
    rw [childType_empty] at tx ⊢
    cases data with
    | @value _ _ _ _ _ M _ _ _ mem ctor red rest =>
      obtain ⟨_, tyD⟩ := tx.regular world.sig .nil
      obtain ⟨_, di⟩ := tyD.dataInv found mem
      exact (world.data found mem dp di).mpr (.value mem ctor red rest)
  | @keptArg t rest b j indices x env body step ih =>
    intro tx
    rw [childType_cons hp] at tx ⊢
    have ft := Interprets.term world.model tx
    apply Real.closure ft
    intro a w arg input steps unfoldings value ev
    have run := step a w arg.chosen input steps unfoldings value ev
    have tz : Typed S (.app true x a) (childType f p rest j indices (Sub.cons a b)) := by
      rw [← childType_inst hp]; exact .app tx arg.checked.left
    have out := ih a w arg.chosen input steps unfoldings value ev tz
    rw [childType_inst hp]
    exact out
  | @droppedArg t rest b j indices x v step ih =>
    intro tx
    rw [childType_cons hp] at tx ⊢
    have ft := Interprets.term world.model tx
    apply Real.erased ft
    intro a arg
    have tz : Typed S (.app false x a) (childType f p rest j indices (Sub.cons a b)) := by
      rw [← childType_inst hp]; exact .app tx arg.checked.left
    rw [childType_inst hp]
    exact ih a arg.chosen tz

end LambdaP.Full
