/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Variables

/-!
# types of constructor fields and motives
-/

namespace LambdaP.Full

variable {S : Signature} {Γ Δ : Ctx} {F : Family} {M : Member} {C : Ctor}

/-- renaming a type. -/
theorem IsType.rename {t r} (d : IsType S Γ t) (h : RenTyped r Γ Δ) :
    IsType S Δ (t.rename r) := by
  obtain ⟨i, ty⟩ := d
  exact ⟨i, ty.rename h⟩

/-- a product over any valid telescope of domains. -/
theorem Valid.pis_type {ds : List (Bool × Tm)} {b}
    (h : Valid S Γ (LambdaP.Full.bound (ds.map Prod.snd)))
    (d : IsType S ((ds.map Prod.snd).reverse ++ Γ) b) : IsType S Γ (pis ds b) := by
  induction ds generalizing Γ with
  | nil => exact d
  | cons a ds ih =>
      obtain ⟨k, t⟩ := a
      cases h with
      | cons ty rest =>
          rw [List.map_cons, List.reverse_cons, List.append_assoc] at d
          obtain ⟨_, dt⟩ := ty
          obtain ⟨_, db⟩ := ih (Γ := t :: Γ) rest d
          exact ⟨_, .pi dt db⟩

/-- the marked telescope of a constructor binds exactly its ordinary fields. -/
theorem endCtx_entries (f n m : Nat) (args : List Arg) (Γ : Ctx) :
    endCtx Γ (entries f n m args) = (args.filterMap Arg.ordinary?).reverse ++ Γ := by
  induction args generalizing Γ m with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | ordinary k t =>
          simp [entries, endCtx, Arg.isOrdinary, Arg.type, Arg.ordinary?, ih]
      | recursive k ds j ix => simp [entries, endCtx, Arg.isOrdinary, List.filterMap_cons, Arg.ordinary?, ih]

/-- the context for a recursive field contains its earlier ordinary fields
and its own domains. -/
theorem Family.Checked.domains {before k ds j ix after}
    (h : Family.Checked S F) (m : M ∈ F.members) (c : C ∈ M.ctors)
    (split : C.args = before ++ .recursive k ds j ix :: after) :
    Valid S (argContext F before) (bound (ds.map Prod.snd)) := by
  cases h with
  | intro _ _ _ types _ =>
      apply Valid.bound
      intro pre t post e
      obtain ⟨l, r, h₁, h₂, h₃⟩ := List.map_eq_append_iff.mp e
      obtain ⟨a, rest, h₄, h₅, _⟩ := List.map_eq_cons_iff.mp h₃
      have d := types _ _ (.domain m c split (show ds = l ++ a :: rest by rw [h₁, h₄]))
      rw [List.reverse_append, List.append_assoc, h₂, h₅] at d
      exact ⟨_, d⟩

/-- the type of any field is formed over the ordinary arguments before it. -/
theorem Family.Checked.field {f before a after} (h : Family.Checked S F)
    (found : S.families f = some F) (m : M ∈ F.members) (c : C ∈ M.ctors)
    (split : C.args = before ++ a :: after) :
    IsType S (argContext F before) (a.type f F.params.length (ordinals before)) := by
  cases a with
  | ordinary k t =>
      cases h with
      | intro _ _ _ types _ => exact ⟨_, types _ _ (.ordinary m c split)⟩
  | recursive k ds j ix =>
      apply (h.domains m c split).pis_type
      have hf := h
      cases h with
      | intro valid _ _ _ uses =>
          have small := valid M m C c k ds j ix (by rw [split]; simp)
          have mem := List.getElem?_eq_getElem small
          have idx := uses _ _ _ (.child m c split mem)
          have pars := hf.vars (before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse
          have whole := hf.form found mem pars (by rw [List.length_reverse]; exact idx)
          rw [List.length_reverse, List.length_append, List.length_map,
            List.reverse_append, List.append_assoc] at whole
          exact ⟨_, whole⟩

/-- the telescope of the remaining fields at a constructor prefix. -/
theorem Family.Checked.remaining {f before rest} (h : Family.Checked S F)
    (found : S.families f = some F) (m : M ∈ F.members) (c : C ∈ M.ctors)
    (split : C.args = before ++ rest) :
    Valid S (argContext F before) (entries f F.params.length (ordinals before) rest) := by
  induction rest generalizing before with
  | nil => exact .nil
  | cons a rest ih =>
      refine .cons (h.field found m c split) ?_
      have next := ih (before := before ++ [a]) (by rw [split, List.append_assoc]; rfl)
      cases a <;> simp [argContext, ordinals, Arg.ordinary?, Arg.isOrdinary] at next ⊢ <;>
        exact next

/-- validity of the whole field telescope. -/
theorem Family.Checked.fields {f} (h : Family.Checked S F)
    (found : S.families f = some F) (m : M ∈ F.members) (c : C ∈ M.ctors) :
    Valid S F.params.reverse (entries f F.params.length 0 C.args) :=
  h.remaining (before := []) found m c rfl

/-- the motive of a member is a type over the parameters. -/
theorem Family.Checked.motive {f j} (h : Family.Checked S F)
    (found : S.families f = some F) (mem : F.members[j]? = some M) (l : Nat) :
    IsType S F.params.reverse (motiveType f F j M l) := by
  have idx := h.indices (List.mem_of_getElem? mem)
  have p := h.vars M.indices.reverse
  rw [List.length_reverse] at p
  have ix : Judg S (M.indices.reverse ++ F.params.reverse)
      (.fields (varSpine M.indices.length 0) (bound M.indices)
        ((varSpine F.params.length M.indices.length).spineSub blank)) := by
    apply idx.variables
    · intro i T v
      rw [show (fun j => j + 0) = (fun j : Nat => j) by rfl, Tm.rename_id]
      exact v
    · intro i hi
      rw [List.length_reverse] at hi
      rw [Nat.zero_add]
      exact var_base _ _ _ _ hi
  unfold motiveType
  apply Valid.pis_type <;> rw [List.map_map, show Prod.snd ∘ (fun t : Tm => (true, t)) = id by rfl, List.map_id]
  · exact idx
  · exact ⟨_, .pi (h.form found mem p ix) .sort⟩

/-- the motives consume exactly one binder per member. -/
theorem motive_length (f F l j ms) : (motiveTele f F l j ms).length = ms.length := by
  induction ms generalizing j <;> simp [motiveTele, *]

/-- the context of parameters and bound motives. -/
def motiveCtx (f : Nat) (F : Family) (l : Nat) : Ctx :=
  endCtx F.params.reverse (motiveTele f F l 0 F.members)

/-- all the motive binders are valid. -/
theorem Family.Checked.motives {f} (h : Family.Checked S F) (found : S.families f = some F)
    (l : Nat) : Valid S F.params.reverse (motiveTele f F l 0 F.members) := by
  suffices ∀ (ms : List Member) (j : Nat) (Δ : Ctx), Δ.length = j →
      (∀ n M, ms[n]? = some M → F.members[j + n]? = some M) →
      Valid S (Δ ++ F.params.reverse) (motiveTele f F l j ms) from
    this F.members 0 [] rfl (by simp)
  intro ms
  induction ms with
  | nil => intros; exact .nil
  | cons M ms ih =>
      intro j Δ len sub
      have ty := (h.motive found (sub 0 M rfl) l).rename (RenTyped.over _ Δ)
      rw [len] at ty
      refine .cons ty (ih (j + 1) (_ :: Δ) (by simp [len]) ?_)
      intro n N e
      rw [show j + 1 + n = j + (n + 1) by omega]
      exact sub (n + 1) N e

end LambdaP.Full
