/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.FieldBinders

/-!
# typing functional induction hypotheses
-/

namespace LambdaP.Full

variable {S : Signature} {F : Family} {Γ Δ : Ctx} {M : Member} {C : Ctor} {f l n : Nat}

/-- declared indices in a larger context. the renaming sends parameters
to the block of variables at the specified offset. -/
theorem Family.Checked.index_vars {r : Ren} {ix}
    (h : Family.Checked S F) (use : IndexUse F Δ M ix)
    (move : RenTyped r (Δ.reverse ++ F.params.reverse) Γ)
    (pars : ∀ i, r (Δ.length + i) = n + i) :
    Judg S Γ (.fields (ix.rename r) (bound M.indices)
      ((varSpine F.params.length n).spineSub blank)) := by
  cases h with
  | intro _ _ _ _ uses =>
      have d := (uses _ _ _ use).rename move
      simp only [Form.rename, Family.base] at d
      rw [spineSub_rename, rename_vars (dest := n) (fun i _ => pars i)] at d
      exact d

/-- applying the bound motive to indices and their major gives a type. -/
theorem Family.Checked.apply_var {j ix s}
    (h : Family.Checked S F) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (move : RenTyped (· + n) (motiveCtx f F l) Γ)
    (idx : Judg S Γ (.fields ix (bound M.indices)
      ((varSpine F.params.length (n + F.members.length)).spineSub blank)))
    (major : Judg S Γ (.typed s
      (.data f j (varSpine F.params.length (n + F.members.length)) ix))) :
    IsType S Γ (.app true (apps (.var (n + (F.members.length - 1 - j))) [] ix) s) := by
  obtain ⟨p, ms⟩ := h.method_vars found move
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp mem
  exact ⟨l, Judg.motive_result mem (get_vars lt n) p ms idx major⟩

/-- applying the domain variables to a renamed recursive field instantiates
the body by lifting that renaming under the domains. -/
theorem apply_domains {ds : List (Bool × Tm)} {r : Ren} {x b}
    (valid : Valid S Δ (bound (ds.map Prod.snd)))
    (move : RenTyped r Δ Γ) (typed : Judg S Γ (.typed x ((pis ds b).rename r))) :
    Judg S (bindCtx (renameTele r 0 ds) Γ)
      (.typed (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (b.rename (Ren.upN ds.length r))) := by
  let σ : Sub := fun i => .var (r i + ds.length)
  have args : Judg S (bindCtx ds Δ) (.fields (varSpine ds.length 0)
      (bound (ds.map Prod.snd)) (fun i => .var (i + ds.length))) := by
    have idRen := RenTyped.over (bindCtx ds Δ) []
    have h := valid.variables (k := 0) (b := fun i => .var (i + ds.length)) idRen
      (by intro i _; rw [List.length_map, Nat.zero_add, Nat.add_comm])
    rw [List.length_map] at h
    exact h
  have actual := args.rename (valid.under move).2
  simp only [Form.rename, varSpine_rename _ _ _ (Nat.le_refl _), Tm.rename, Ren.upN_old]
    at actual
  have shifted := typed.rename (RenTyped.over Γ ((renameTele r 0 ds).map Prod.snd).reverse)
  simp only [Form.rename, List.length_reverse, List.length_map, renameTele_length,
    Tm.rename_rename] at shifted
  rw [rename_eq_subst (pis ds b)] at shifted
  have out := Judg.apps_type (σ := σ) (ds := ds) (b := b) shifted actual
  have same : (varSpine ds.length 0).spineSub σ =
      fun i => Tm.var (Ren.upN ds.length r i) := by
    funext i
    by_cases lt : i < ds.length
    · rw [var_base _ _ _ _ lt, upN_below_ren _ _ _ lt, Nat.zero_add]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
      have e := Tm.spine_tail (vars_spine ds.length 0) σ j
      rw [length_vars] at e
      rw [Nat.add_comm ds.length j, e, Ren.upN_old]
  rw [same, ← rename_eq_subst] at out
  exact out

/-- the induction hypothesis for a field is a type under all fields and
any earlier hypotheses. -/
theorem Family.Checked.hypothesis {before k ds j ix after}
    (h : Family.Checked S F) (found : S.families f = some F)
    (m : M ∈ F.members) (c : C ∈ M.ctors)
    (split : C.args = before ++ .recursive k ds j ix :: after)
    (ren : RenTyped (· + n) (fieldCtx f F l C.args) Γ) :
    let r := fun i => skip (flagsOf before) F.members.length i +
      (C.args.length - before.length) + n
    let motive := Tm.var (ds.length + n + C.args.length + (F.members.length - 1 - j))
    let field := Tm.var (ds.length + n + (C.args.length - 1 - before.length))
    IsType S Γ (pis (renameTele r 0 ds)
      (.app true (apps motive [] (ix.rename (Ren.upN ds.length r)))
        (apps field (ds.map Prod.fst) (varSpine ds.length 0)))) := by
  have size : C.args.length = before.length + (after.length + 1) := by simp [split]
  have len : C.args.length - before.length = after.length + 1 := by omega
  have pos : C.args.length - 1 - before.length = after.length := by omega
  dsimp only
  rw [len, pos]
  let r := fun i => skip (flagsOf before) F.members.length i + (after.length + 1) + n
  have move : RenTyped r (argContext F before) Γ := by
    have extra := ren
    rw [split] at extra
    unfold fieldCtx bindCtx at extra
    rw [fieldBinders_split, List.map_append, List.reverse_append, List.append_assoc] at extra
    let tail := fieldBinders f F.params.length F.members.length (flagsOf before)
      (ordinals before) (.recursive k ds j ix :: after)
    have e := (ordinary_move f F l before).comp ((RenTyped.over (fieldCtx f F l before)
      (tail.map Prod.snd).reverse).comp extra)
    rw [List.length_reverse, List.length_map, fieldBinders_length, List.length_cons] at e
    exact e
  have domains := h.domains m c split
  obtain ⟨valid, under⟩ := domains.under move
  apply valid.pis_type
  have small : j < F.members.length := by
    cases h with
    | intro targets _ _ _ _ => exact targets M m C c k ds j ix (by rw [split]; simp)
  have mem := List.getElem?_eq_getElem small
  have use := IndexUse.child m c split mem
  let offset := ds.length + n + C.args.length
  have lifted : RenTyped (· + offset) (motiveCtx f F l) (bindCtx (renameTele r 0 ds) Γ) := by
    have e := ((field_move f F l C.args).comp ren).comp
      (RenTyped.over Γ ((renameTele r 0 ds).map Prod.snd).reverse)
    rw [List.length_reverse, List.length_map, renameTele_length] at e
    rw [show (· + offset) = (fun i => i + C.args.length + n + ds.length) by
      funext i; unfold offset; omega]
    exact e
  have par : ∀ i, Ren.upN ds.length r
      ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).length + i) =
      offset + F.members.length + i := by
    intro i
    rw [List.length_append, List.length_map, show (before.filterMap Arg.ordinary?).length +
      ds.length + i = ordinals before + i + ds.length by unfold ordinals; omega, Ren.upN_old]
    unfold r offset
    rw [skip_old]
    omega
  have idx := h.index_vars use (r := Ren.upN ds.length r)
    (Γ := bindCtx (renameTele r 0 ds) Γ)
    (by rw [List.reverse_append, List.append_assoc]; exact under) par
  refine h.apply_var found mem lifted idx ?_
  have field := field_slot (S := S) split ren
  have app := apply_domains (b := .data f j (varSpine F.params.length
    (ordinals before + ds.length)) ix) domains move field
  simp only [Tm.rename] at app
  rw [rename_vars (dest := offset + F.members.length) (by
    intro i _
    have e := par i
    rw [List.length_append, List.length_map] at e
    exact e), show n + after.length + ds.length = ds.length + n + after.length by omega] at app
  exact app

end LambdaP.Full
