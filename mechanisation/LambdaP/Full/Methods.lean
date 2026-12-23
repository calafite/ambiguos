/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Hypotheses

/-!
# formation of the computed method telescope
-/

namespace LambdaP.Full

variable {S : Signature} {F : Family} {Γ : Ctx} {M : Member} {C : Ctor} {f l n : Nat}

/-- every recorded recursive field is at the stated position, with the
stated flags of earlier arguments. -/
theorem recursives_at {args pos flags k ds j ix}
    (mem : (pos, flags, k, ds, j, ix) ∈ recursives [] 0 args) :
    ∃ before after, args = before ++ .recursive k ds j ix :: after ∧
      pos = before.length ∧ flags = flagsOf before := by
  suffices ∀ tail pre, args = pre ++ tail →
      (pos, flags, k, ds, j, ix) ∈ recursives (flagsOf pre) pre.length tail →
      ∃ before after, args = before ++ .recursive k ds j ix :: after ∧
        pos = before.length ∧ flags = flagsOf before from this args [] rfl mem
  intro tail
  induction tail with
  | nil => simp [recursives]
  | cons a tail ih =>
      intro pre e found
      have next := ih (pre ++ [a]) (by rw [e, List.append_assoc]; rfl)
      simp only [flagsOf, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.length_append, List.length_singleton]
        at next
      cases a with
      | ordinary => exact next found
      | recursive =>
          rw [recursives, List.mem_cons] at found
          rcases found with eq | later
          · cases eq; exact ⟨pre, tail, e, rfl, rfl⟩
          · exact next later

/-- the telescope of all hypotheses is valid after the fields. -/
theorem Family.Checked.hypotheses (h : Family.Checked S F) (found : S.families f = some F)
    (m : M ∈ F.members) (c : C ∈ M.ctors) (l : Nat) :
    Valid S (fieldCtx f F l C.args)
      (bound ((hypothesisBinders F.members.length C.args.length 0
        (recursives [] 0 C.args)).map Prod.snd)) := by
  suffices ∀ rs n Γ, RenTyped (· + n) (fieldCtx f F l C.args) Γ →
      (∀ r ∈ rs, r ∈ recursives [] 0 C.args) →
      Valid S Γ (bound ((hypothesisBinders F.members.length C.args.length n rs).map Prod.snd))
      from this _ 0 _ (RenTyped.over _ []) (fun _ e => e)
  intro rs
  induction rs with
  | nil => intros; exact .nil
  | cons r rs ih =>
      intro n Γ ren subset
      obtain ⟨pos, flags, k, ds, j, ix⟩ := r
      obtain ⟨before, after, split, rfl, rfl⟩ := recursives_at (subset _ (.head _))
      refine .cons (h.hypothesis found m c split ren) (ih (n + 1) _ ?_ ?_)
      · exact ren.comp (s := Nat.succ) (fun _ _ v => .there v)
      · exact fun _ e => subset _ (.tail _ e)

/-- the result of a method is a type under all fields and hypotheses. -/
theorem Family.Checked.method_result {j c} (h : Family.Checked S F)
    (found : S.families f = some F) (mem : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C)
    (ren : RenTyped (· + n) (fieldCtx f F l C.args) Γ) :
    IsType S Γ (.app true
      (apps (.var (n + C.args.length + (F.members.length - 1 - j))) []
        (C.result.rename fun i => skip (flagsOf C.args) F.members.length i + n))
      (.con f j c (varSpine F.params.length (n + C.args.length + F.members.length))
        (varSpine C.args.length n))) := by
  have m := List.mem_of_getElem? mem
  have d := List.mem_of_getElem? ctor
  have move := (field_move f F l C.args).comp ren
  simp only [Nat.add_assoc, Nat.add_comm C.args.length n] at move
  have r := (ordinary_move f F l C.args).comp ren
  have idx := h.index_vars (n := n + C.args.length + F.members.length) (.result m d) r
    (fun i => by change skip (flagsOf C.args) _ (ordinals C.args + i) + n = _
                 rw [skip_old]; omega)
  refine h.apply_var found mem move idx ?_
  obtain ⟨args, base⟩ := h.field_vars found m d ren
  have params := (h.method_vars found move).1
  have typed := h.form found mem params idx
  have scope : C.result.Scoped (argContext F C.args).length := by
    cases h with
    | intro _ _ _ _ uses => exact (uses _ _ _ (.result m d)).fields_scoped
  have eq := C.result.subst_scoped _ _ _ scope base
  rw [← rename_eq_subst] at eq
  rw [← eq] at typed ⊢
  exact .con found mem ctor params args typed

/-- each induction hypothesis adds exactly one binder. -/
theorem hypothesis_length (m a n rs) : (hypothesisBinders m a n rs).length = rs.length := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
      obtain ⟨_, _, _, _, _, _⟩ := r
      simp [hypothesisBinders, ih]

/-- every computed method is a type over the parameters and motives. -/
theorem Family.Checked.method {j c} (h : Family.Checked S F)
    (found : S.families f = some F) (mem : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C) (l : Nat) :
    IsType S (motiveCtx f F l) (methodType f F j c C) := by
  have m := List.mem_of_getElem? mem
  have d := List.mem_of_getElem? ctor
  apply (h.binders found m d l).pis_type
  apply (h.hypotheses found m d l).pis_type
  have r := RenTyped.over (fieldCtx f F l C.args)
    ((hypothesisBinders F.members.length C.args.length 0
      (recursives [] 0 C.args)).map Prod.snd).reverse
  rw [List.length_reverse, List.length_map, hypothesis_length] at r
  exact h.method_result found mem ctor r

/-- the flattened enumeration lists only declared constructors. -/
theorem Family.enumerated {j c} (e : (j, c, C) ∈ F.constructors) :
    ∃ M, F.members[j]? = some M ∧ M.ctors[c]? = some C := by
  obtain ⟨cs, outer, inner⟩ := List.mem_flatten.mp e
  obtain ⟨⟨M, i⟩, mem, rfl⟩ := List.mem_map.mp outer
  obtain ⟨⟨D, k⟩, ctor, eq⟩ := List.mem_map.mp inner
  cases eq
  exact ⟨M, List.mem_zipIdx_iff_getElem?.mp mem, List.mem_zipIdx_iff_getElem?.mp ctor⟩

/-- all the methods are types. no method depends on another. -/
theorem Family.Checked.methods (h : Family.Checked S F) (found : S.families f = some F)
    (l : Nat) : Valid S (motiveCtx f F l) (methodTele f F) := by
  unfold methodTele
  generalize eq : F.constructors = cs
  have sub : ∀ x ∈ cs, x ∈ F.constructors := by rw [eq]; exact fun _ e => e
  clear eq
  induction cs with
  | nil => exact .nil
  | cons x cs ih =>
      obtain ⟨j, c, C⟩ := x
      obtain ⟨M, m, d⟩ := Family.enumerated (sub _ (.head _))
      exact .cons (h.method found m d l) (ih fun _ e => sub _ (.tail _ e))

end LambdaP.Full
