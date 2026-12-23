/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.FamilyInstance

/-!
# interpretation of the domains and indices of recursive fields
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f : Nat} {p : Tm}
  {Γ Δ : Ctx} {σ τ : Sub} {M : Member} {C : Ctor} {before after : List Arg}
  {k : Bool} {ds : List (Bool × Tm)} {j : Nat} {ix : Tm}

/-- a product stays at the family level when all its domains are small. -/
theorem Judg.smallPis {i t}
    (small : ∀ before A after, ds.map Prod.snd = before ++ A :: after →
      ∃ n, n ≤ i ∧ Judg S (before.reverse ++ Γ) (.typed A (.sort n)))
    (body : Judg S ((ds.map Prod.snd).reverse ++ Γ) (.typed t (.sort i))) :
    Judg S Γ (.typed (pis ds t) (.sort i)) := by
  induction ds generalizing Γ with
  | nil => exact body
  | cons a ds ih =>
    obtain ⟨mark, A⟩ := a
    obtain ⟨n, bound, ty⟩ := small [] A _ rfl
    rw [List.map_cons, List.reverse_cons, List.append_assoc] at body
    have b := ih (Γ := A :: Γ) (by
      intro before B after split
      have h := small (A :: before) B after (by rw [List.map_cons, split]; rfl)
      rw [List.reverse_cons, List.append_assoc] at h
      exact h) body
    have h := Judg.pi (k := mark) ty b
    rw [Nat.max_eq_right bound] at h
    exact h

/-- the recursive field itself is formed at the family level. -/
theorem Presentation.childForm (d : Presentation S R f F) (m : M ∈ F.members)
    (c : C ∈ M.ctors) (e : C.args = before ++ .recursive k ds j ix :: after) :
    Judg S (argContext F before)
      (.typed ((Arg.recursive k ds j ix).type f F.params.length (ordinals before))
        (.sort F.level)) := by
  have chk := d.check
  cases d.check with
  | intro targets _ _ _ uses =>
    have mem := List.getElem?_eq_getElem (targets M m C c k ds j ix (by rw [e]; simp))
    have idx := uses _ _ _ (.child m c e mem)
    have pars := chk.vars (before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse
    have form := chk.form d.found mem pars (by rw [List.length_reverse]; exact idx)
    rw [List.length_reverse, List.length_append, List.length_map,
      List.reverse_append, List.append_assoc] at form
    refine Judg.smallPis ?_ form
    intro pre A post split
    have decl := covered_domain m c e (before.filterMap Arg.ordinary? ++ pre) A post
      (by rw [split, List.append_assoc])
    refine ⟨_, d.small _ _ decl, ?_⟩
    have h := (d.types _ _ decl).1
    rw [List.reverse_append, List.append_assoc] at h
    exact h

/-- substitution distributes over a marked product telescope. -/
theorem pis_subst (σ : Sub) (t : Tm) (ds : List (Bool × Tm)) (n : Nat) :
    (pis ds t).subst (Sub.upN n σ) =
      pis (substTele σ n ds) (t.subst (Sub.upN (n + ds.length) σ)) := by
  induction ds generalizing n with
  | nil => rfl
  | cons a ds ih =>
    obtain ⟨k, A⟩ := a
    simp only [pis, Tm.subst, substTele, List.length_cons]
    rw [show n + (ds.length + 1) = n + 1 + ds.length by omega]
    exact congrArg (Tm.pi k _) (ih (n + 1))

/-- weakening the parameter variables changes just their offset. -/
theorem varSpine_add (n m a : Nat) :
    (varSpine n m).rename (· + a) = varSpine n (m + a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [varSpine, varSpine, Tm.rename, Tm.rename, ih, show m + n + a = m + a + n by omega]

/-- closing the recursive field gives exactly the type in the model. -/
theorem Above.child (h : Above F p Δ σ) (f k ds j ix) :
    ((Arg.recursive k ds j ix).type f F.params.length Δ.length).subst σ =
      childType f p ds j ix σ := by
  unfold Arg.type childType
  rw [show (pis ds _).subst σ = _ from pis_subst σ _ ds 0, Nat.zero_add, Tm.subst,
    ← varSpine_add, weaken_subst, show _ = p from h]

/-- functionality at a recursive field with its parameters read in each context. -/
theorem Presentation.childEqual {p'} (d : Presentation S R f F)
    (m : M ∈ F.members) (c : C ∈ M.ctors) (e : C.args = before ++ .recursive k ds j ix :: after)
    (env : Env S R (argContext F before) σ τ)
    (l : Above F p (before.filterMap Arg.ordinary?) σ)
    (r : Above F p' (before.filterMap Arg.ordinary?) τ) :
    Equal S (childType f p ds j ix σ) (childType f p' ds j ix τ) (.sort F.level) := by
  rw [← l.child f k, ← r.child f k]
  exact (d.childForm m c e).functional env.typed env.equal

/-- the head type of a member respects equal parameters and related indices. -/
theorem Presentation.dataEqual {p' N u v} (d : Presentation S R f F)
    (mem : F.members[j]? = some N)
    (params : SpineAt S R (bound F.params) blank p p p')
    (indices : SpineAt S R (bound N.indices) (p.spineSub blank) u u v) :
    Equal S (.data f j p u) (.data f j p' v) (.sort F.level) :=
  .dataCong d.found mem params.second indices.second
    (d.check.form d.found mem params.first.1 indices.first.1)

/-- the recursive indices respect every related tuple in the domain. -/
theorem Presentation.children (d : Presentation S R f F) (params : Parameters S R F p) :
    Children S (meaningOf S R) f F p := by
  intro M m C c before k ds j ix after e s s' l r w
  have env := w.env (d.telescope (covered_ordinary m c e)) (d.environment params)
  refine ⟨d.childEqual m c e env (params.above.tele w) (params.above.teleRight w), ?_⟩
  intro z z' b b' domain
  have all := w.append domain
  have full := all.env (d.telescope (covered_domain m c e)) (d.environment params)
  cases d.check with
  | intro targets _ _ _ _ =>
    have mem := List.getElem?_eq_getElem (targets M m C c k ds j ix (by rw [e]; simp))
    have h := d.indices (.child m c e mem) full (params.above.tele all)
    exact ⟨d.dataEqual mem params h, _, mem, _, _, h.tele _⟩

/-- all the laws required by a closed member follow from its declaration. -/
theorem Presentation.lawful (d : Presentation S R f F) (params : Parameters S R F p) :
    Lawful S (meaningOf S R) f F p := ⟨d.coherent params, d.children params⟩

/-- the interpretation of a member at any witnessed indices. -/
theorem Presentation.meaning (d : Presentation S R f F) (mem : F.members[j]? = some M)
    (params : Parameters S R F p)
    (indices : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix ix) :
    Meaning S R F.level (.data f j p ix) (dataSem S R (meaningOf S R) f F p j ix) :=
  .data (.refl (d.check.form d.found mem params.first.1 indices.first.1))
    d.found mem (indices.tele _) d.small
    (fun _ _ _ _ _ _ decl w => (d.instances params decl w).meanings.1)
    (fun _ _ _ _ _ _ decl w => (d.instances params decl w).meanings.2)
    (fun _ _ _ _ _ _ decl w => (d.instances params decl w).checked.equal)
    (d.children params)

end LambdaP.Full
