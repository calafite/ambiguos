/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Telescopes

/-!
# variables for a whole telescope
-/

namespace LambdaP.Full

variable {S : Signature} {Γ Δ : Ctx}

/-- identity renaming. -/
theorem Tm.rename_id (t : Tm) : t.rename (fun i => i) = t := by
  rw [rename_eq_subst, Tm.subst_var]

/-- weakening over an arbitrary list of new variables. -/
theorem RenTyped.over (Γ Δ : Ctx) : RenTyped (· + Δ.length) Γ (Δ ++ Γ) := by
  induction Δ with
  | nil =>
      intro i A h
      rw [show (fun j => j + ([] : Ctx).length) = (fun j => j) by rfl, Tm.rename_id]
      exact h
  | cons a Δ ih =>
      intro i A h
      have v := Lookup.there (B := a) (ih i A h)
      simp only [Tm.shift, Tm.rename_rename] at v
      exact v

/-- composite renaming. -/
theorem RenTyped.comp {Ξ r s} (h : RenTyped r Γ Δ) (k : RenTyped s Δ Ξ) :
    RenTyped (fun n => s (r n)) Γ Ξ := by
  intro i A v
  rw [← Tm.rename_rename]
  exact k _ _ (h _ _ v)

/-- the tail of a spine substitution is its original base. -/
theorem Tm.spine_tail {s : Tm} (sp : s.IsSpine) (b : Sub) (i : Nat) :
    s.spineSub b (i + s.length) = b i := by
  induction s generalizing b i with
  | nil => rfl
  | cons a t _ ih =>
      rw [Tm.length, Tm.spineSub, show i + (t.length + 1) = i + 1 + t.length by omega,
        ih sp]
      rfl
  | _ => exact sp.elim

/-- length of a variable spine. -/
theorem length_vars (n i) : (varSpine n i).length = n := by
  induction n <;> simp [varSpine, Tm.length, *]

/-- a variable spine has the required shape. -/
theorem vars_spine (n i) : (varSpine n i).IsSpine := by
  induction n <;> simp [varSpine, Tm.IsSpine, *]

/-- the substitution built from variables agrees with the offset renaming. -/
theorem var_base (n offset : Nat) (σ : Sub) :
    ∀ i, i < n → (varSpine n offset).spineSub σ i = .var (offset + i) := by
  induction n generalizing σ with
  | zero => intro i h; omega
  | succ n ih =>
      intro i h
      by_cases hi : i < n
      · exact ih _ i hi
      · have e : i = n := by omega
        subst i
        have tail := Tm.spine_tail (vars_spine n offset) (Sub.cons (.var (offset + n)) σ) 0
        rw [length_vars, Nat.zero_add, Sub.cons] at tail
        exact tail

/-- reconstructing a spine by its substitution. -/
theorem Tm.spine_vars {s : Tm} (sp : s.IsSpine) (b : Sub) :
    (varSpine s.length 0).subst (s.spineSub b) = s := by
  induction s generalizing b with
  | nil => rfl
  | cons a t _ ih =>
      rw [Tm.length, varSpine, Tm.subst, Tm.spineSub, Tm.subst, Tm.spine_tail (s := t) sp, ih sp]
      rfl
  | _ => exact sp.elim

/-- parameters under a telescope are read from the base. -/
theorem Tm.spine_offset {s : Tm} (sp : s.IsSpine) (b : Sub) (n : Nat) :
    (varSpine n s.length).subst (s.spineSub b) = (varSpine n 0).subst b := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [varSpine, varSpine, Tm.subst, Tm.subst, Tm.subst, Tm.subst,
        Nat.add_comm s.length n, Tm.spine_tail sp, Nat.zero_add, ih]

/-- typed spines have the length of their telescope. -/
theorem Judg.fields_length {s es b} (d : Judg S Γ (.fields s es b)) :
    s.length = es.length := by
  induction es generalizing s b with
  | nil => cases d; rfl
  | cons t ts ih =>
      cases d with
      | cons _ rest => exact congrArg Nat.succ (ih rest)

/-- length of a spine over an ordinary telescope. -/
theorem Judg.bound_length {s ts b} (d : Judg S Γ (.fields s (LambdaP.Full.bound ts) b)) :
    s.length = ts.length := by simpa [bound] using d.fields_length

/-- variables of a valid telescope give a typed spine. the base agrees
with the variables of the surrounding context. -/
theorem Valid.variables {ts : List Tm} (h : Valid S Δ (LambdaP.Full.bound ts)) {k : Nat} {b : Sub}
    (ren : RenTyped (· + k) (ts.reverse ++ Δ) Γ)
    (base : ∀ i, i < Δ.length → b i = .var (k + ts.length + i)) :
    Judg S Γ (.fields (varSpine ts.length k) (LambdaP.Full.bound ts) b) := by
  induction ts generalizing b Δ with
  | nil => exact .nil
  | cons t ts ih =>
      cases h with
      | cons ty rest =>
          rw [List.reverse_cons, List.append_assoc] at ren
          change RenTyped _ (ts.reverse ++ t :: Δ) _ at ren
          have move := (RenTyped.over (t :: Δ) ts.reverse).comp ren
          have v := move _ _ .here
          simp only [List.length_reverse, Nat.zero_add, Tm.shift, Tm.rename_rename] at v
          refine .cons ?_ (ih (Δ := t :: Δ) rest ren ?_)
          · obtain ⟨_, dt⟩ := ty
            rw [Nat.add_comm ts.length k, rename_eq_subst] at v
            apply Judg.var
            change Lookup _ _ (t.subst b)
            rw [t.subst_scoped _ b (fun i => .var (i + 1 + ts.length + k)) dt.scoped
              (fun i hi => by rw [base i hi, List.length_cons]; congr 1; omega)]
            exact v
          · intro i hi
            cases i with
            | zero => rfl
            | succ i =>
                change b i = _
                rw [base i (by simpa using hi), List.length_cons]
                congr 1; omega

/-- the parameters remain available under any list of local binders. -/
theorem Family.Checked.vars {F} (h : Family.Checked S F) (Δ : Ctx) :
    Judg S (Δ ++ F.params.reverse)
      (.fields (varSpine F.params.length Δ.length) (bound F.params) blank) := by
  apply h.params.variables
  · rw [List.append_nil]
    exact RenTyped.over _ _
  · intro i hi; cases hi

end LambdaP.Full
