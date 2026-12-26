/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.BinderContext

/-!
# formation and lookup of the fields of a method
-/

namespace LambdaP.Full

variable {S : Signature} {F : Family} {Γ : Ctx} {M : Member} {C : Ctor} {f l n : Nat}

/-- the variables at a split include the selected field at its renamed type. -/
theorem field_slot {before a after} (split : C.args = before ++ a :: after)
    (ren : RenTyped (· + n) (fieldCtx f F l C.args) Γ) :
    Judg S Γ (.typed (.var (n + after.length))
      ((a.type f F.params.length (ordinals before)).rename
        (fun i => skip (flagsOf before) F.members.length i + (after.length + 1) + n))) := by
  rw [split] at ren
  unfold fieldCtx at ren
  rw [fieldBinders_split, fieldBinders] at ren
  unfold bindCtx at ren
  rw [List.map_append, List.reverse_append, List.map_cons, List.reverse_cons,
    List.append_assoc, List.append_assoc] at ren
  let tail := fieldBinders f F.params.length F.members.length
    (a.isOrdinary :: flagsOf before)
    (if a.isOrdinary then ordinals before + 1 else ordinals before) after
  let A := (a.type f F.params.length (ordinals before)).rename
    (skip (flagsOf before) F.members.length)
  have e := (RenTyped.over (A :: fieldCtx f F l before)
    (tail.map Prod.snd).reverse).comp ren
  have d := e _ _ .here
  simp only [List.length_reverse, List.length_map, tail, fieldBinders_length, Nat.zero_add,
    Tm.shift, A, Tm.rename_rename] at d
  rw [Nat.add_comm n after.length]
  apply Judg.var
  rw [show (fun i => skip (flagsOf before) F.members.length i + (after.length + 1) + n) =
      (fun i => (skip (flagsOf before) F.members.length i).succ + after.length + n) by
        funext i; omega]
  exact d

/-- the field binders form a valid telescope in the motive context. -/
theorem Family.Checked.binders (h : Family.Checked S F) (found : S.families f = some F)
    (m : M ∈ F.members) (c : C ∈ M.ctors) (l : Nat) :
    Valid S (motiveCtx f F l) (bound
      ((fieldBinders f F.params.length F.members.length [] 0 C.args).map Prod.snd)) := by
  suffices ∀ rest before, C.args = before ++ rest →
      Valid S (fieldCtx f F l before) (bound
        ((fieldBinders f F.params.length F.members.length (flagsOf before)
          (ordinals before) rest).map Prod.snd)) from this C.args [] rfl
  intro rest
  induction rest with
  | nil => intros; exact .nil
  | cons a rest ih =>
      intro before split
      refine .cons ((h.field found m c split).rename (ordinary_move f F l before)) ?_
      have d := ih (before ++ [a]) (by rw [split, List.append_assoc]; rfl)
      rw [fieldCtx_snoc] at d
      cases a <;> simp [bound, List.filterMap_cons, flagsOf, ordinals, Arg.ordinary?, Arg.isOrdinary] at d ⊢ <;> exact d

/-- in the field context, the variables give a complete constructor spine.
the final substitution selects just the ordinary variables and parameters. -/
theorem Family.Checked.field_vars (h : Family.Checked S F) (found : S.families f = some F)
    (m : M ∈ F.members) (c : C ∈ M.ctors)
    (ren : RenTyped (· + n) (fieldCtx f F l C.args) Γ) :
    let p := varSpine F.params.length (n + C.args.length + F.members.length)
    let es := entries f F.params.length 0 C.args
    let xs := varSpine C.args.length n
    Judg S Γ (.fields xs es (p.spineSub blank)) ∧
      ∀ i, i < (argContext F C.args).length →
        fieldSub es xs (p.spineSub blank) i =
          .var (skip (flagsOf C.args) F.members.length i + n) := by
  suffices ∀ rest before σ, C.args = before ++ rest →
      (∀ i, i < (argContext F before).length →
        σ i = Tm.var (skip (flagsOf before) F.members.length i + rest.length + n)) →
      let es := entries f F.params.length (ordinals before) rest
      let xs := varSpine rest.length n
      Judg S Γ (.fields xs es σ) ∧
        ∀ i, i < (argContext F C.args).length →
          fieldSub es xs σ i = .var (skip (flagsOf C.args) F.members.length i + n) by
    apply this C.args [] _ rfl
    intro i small
    simp [argContext] at small
    rw [var_base _ _ _ _ small]
    simp only [flagsOf, List.map_nil, List.reverse_nil, skip]
    congr 1; omega
  intro rest
  induction rest with
  | nil =>
      intro before σ split base
      rw [List.append_nil] at split
      subst before
      exact ⟨.nil, base⟩
  | cons a rest ih =>
      intro before σ split base
      have typed := field_slot (S := S) split ren
      obtain ⟨_, domain⟩ := h.field found m c split
      rw [List.length_cons] at base
      rw [rename_eq_subst, ← Tm.subst_scoped _ _ σ _ domain.scoped base] at typed
      have next := ih (before ++ [a])
        (if a.isOrdinary then Sub.cons (.var (n + rest.length)) σ else σ)
        (by rw [split, List.append_assoc]; rfl)
      have more : ordinals (before ++ [a]) =
          if a.isOrdinary then ordinals before + 1 else ordinals before := by
        cases a <;> simp [ordinals, Arg.isOrdinary, Arg.ordinary?]
      rw [more] at next
      suffices hb : ∀ i, i < (argContext F (before ++ [a])).length →
          (if a.isOrdinary then Sub.cons (.var (n + rest.length)) σ else σ) i =
            Tm.var (skip (flagsOf (before ++ [a])) F.members.length i + rest.length + n) from
        ⟨.cons typed (next hb).1, (next hb).2⟩
      intro i hi
      rw [skip_snoc]
      cases a with
      | ordinary k t =>
          simp [argContext, Arg.ordinary?] at hi
          cases i with
          | zero => simp [Arg.isOrdinary, Sub.cons, skip, Ren.up, Nat.add_comm]
          | succ i =>
              simp only [Arg.isOrdinary, ↓reduceIte, Sub.cons, skip, Ren.up]
              rw [base i (by simp [argContext]; omega)]
              congr 1; omega
      | recursive k ds j ix =>
          simp [List.filterMap_cons, argContext, Arg.ordinary?] at hi
          simp only [Arg.isOrdinary, Bool.false_eq_true, ↓reduceIte, skip]
          rw [base i (by simpa [argContext] using hi)]
          congr 1; omega

/-- the parameter and motive variables in the method context. -/
theorem Family.Checked.method_vars (h : Family.Checked S F) (found : S.families f = some F)
    (move : RenTyped (· + n) (motiveCtx f F l) Γ) :
    let p := varSpine F.params.length (n + F.members.length)
    Judg S Γ (.fields p (bound F.params) blank) ∧
      Judg S Γ (.fields (varSpine F.members.length n) (motiveTele f F l 0 F.members)
        (p.spineSub blank)) := by
  constructor
  · apply h.params.variables
    · rw [List.append_nil]
      have r := (motive_move f F l).comp move
      simp only [Nat.add_assoc, Nat.add_comm F.members.length n] at r
      exact r
    · intro i hi; cases hi
  · have v := h.motives found l
    rw [motives_bound] at v ⊢
    unfold motiveCtx at move
    rw [motives_bound, endCtx_bound] at move
    have len : ((motiveTele f F l 0 F.members).map Entry.type).length = F.members.length := by
      rw [List.length_map, motive_length]
    have base : ∀ i, i < F.params.reverse.length →
        (varSpine F.params.length (n + F.members.length)).spineSub blank i =
          .var (n + ((motiveTele f F l 0 F.members).map Entry.type).length + i) := by
      rw [List.length_reverse, len]
      exact var_base _ _ _
    have d := v.variables move base
    rw [len] at d
    exact d

end LambdaP.Full
