/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Motives

/-!
# contexts inside a method
-/

namespace LambdaP.Full

variable {S : Signature} {F : Family} {Γ Δ : Ctx}

/-- the context under a list of marked binders. -/
abbrev bindCtx (ds : List (Bool × Tm)) (Γ : Ctx) := (ds.map Prod.snd).reverse ++ Γ

/-- the context after one binder and a tail of binders. -/
theorem bindCtx_cons (a : Bool × Tm) (ds Γ) :
    bindCtx (a :: ds) Γ = bindCtx ds (a.2 :: Γ) := by simp [bindCtx]

/-- length of the list of binders after renaming. -/
theorem renameTele_length (r : Ren) (n : Nat) (ds) :
    (renameTele r n ds).length = ds.length := by
  induction ds generalizing n with
  | nil => rfl
  | cons a ds ih => cases a; simp [renameTele, ih]

/-- lifting a renaming over a sum of lengths. -/
theorem Ren.upN_add (n m : Nat) (r : Ren) :
    Ren.upN (n + m) r = Ren.upN m (Ren.upN n r) := by
  induction m <;> simp [Ren.upN, *]

/-- a lifted renaming acts by the original renaming on older variables. -/
theorem Ren.upN_old (n i : Nat) (r : Ren) : Ren.upN n r (i + n) = r i + n := by
  induction n <;> simp [Ren.upN, Ren.up, Nat.add_assoc, *]

/-- extending a renaming under a typed telescope also types all renamed domains. -/
theorem Valid.under {ds : List (Bool × Tm)} {r}
    (h : Valid S Γ (LambdaP.Full.bound (ds.map Prod.snd))) (move : RenTyped r Γ Δ) :
    Valid S Δ (LambdaP.Full.bound ((renameTele r 0 ds).map Prod.snd)) ∧
    RenTyped (Ren.upN ds.length r) (bindCtx ds Γ) (bindCtx (renameTele r 0 ds) Δ) := by
  suffices ∀ (ts : List (Bool × Tm)) (n : Nat) (Ξ Ω : Ctx),
      Valid S Ξ (LambdaP.Full.bound (ts.map Prod.snd)) → RenTyped (Ren.upN n r) Ξ Ω →
      Valid S Ω (LambdaP.Full.bound ((renameTele r n ts).map Prod.snd)) ∧
      RenTyped (Ren.upN (n + ts.length) r) (bindCtx ts Ξ) (bindCtx (renameTele r n ts) Ω) by
    simpa using this ds 0 Γ Δ h move
  intro ts
  induction ts with
  | nil => exact fun _ _ _ _ e => ⟨.nil, e⟩
  | cons a ts ih =>
      obtain ⟨k, A⟩ := a
      intro n Ξ Ω v e
      cases v with
      | cons ty rest =>
          obtain ⟨ok, ren⟩ := ih (n + 1) (A :: Ξ) _ rest (e.up A)
          rw [renameTele, bindCtx_cons, bindCtx_cons, List.length_cons,
            show n + (ts.length + 1) = n + 1 + ts.length by omega]
          exact ⟨.cons (ty.rename e) ok, ren⟩

/-- field binders use one variable per field. -/
theorem fieldBinders_length (f p m flags n args) :
    (fieldBinders f p m flags n args).length = args.length := by
  induction args generalizing flags n <;> simp [fieldBinders, *]

/-- the flags for moving an ordinary context into method scope. -/
abbrev flagsOf (args : List Arg) := (args.map Arg.isOrdinary).reverse

/-- extending the ordinary context by a field. -/
theorem skip_snoc (args : List Arg) (a : Arg) (m : Nat) :
    skip (flagsOf (args ++ [a])) m = skip (a.isOrdinary :: flagsOf args) m := by
  simp [flagsOf]

/-- induction by extending a list on the right. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ as a, motive as → motive (as ++ [a])) :
    motive xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons a as ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

/-- parameters are older than all fields and motives. -/
theorem skip_old (args : List Arg) (m i : Nat) :
    skip (flagsOf args) m (ordinals args + i) = args.length + m + i := by
  induction args using snoc_induction with
  | nil => simp [ordinals, flagsOf, skip, Nat.add_comm]
  | append_singleton as a ih =>
      rw [skip_snoc, List.length_append, List.length_singleton]
      cases a with
      | ordinary k t =>
          have e : ordinals (as ++ [.ordinary k t]) = ordinals as + 1 := by
            simp [ordinals, Arg.ordinary?]
          rw [e, show ordinals as + 1 + i = ordinals as + i + 1 by omega]
          simp only [Arg.isOrdinary, skip, Ren.up, ih]
          omega
      | recursive k ds j ix =>
          have e : ordinals (as ++ [.recursive k ds j ix]) = ordinals as := by
            simp [ordinals, Arg.ordinary?]
          rw [e]
          simp only [Arg.isOrdinary, skip, ih]
          omega

/-- the context under the fields of a method. -/
abbrev fieldCtx (f : Nat) (F : Family) (l : Nat) (args : List Arg) : Ctx :=
  bindCtx (fieldBinders f F.params.length F.members.length [] 0 args) (motiveCtx f F l)

/-- the parameter context embeds into the motive context. -/
theorem motive_move (f F l) :
    RenTyped (· + F.members.length) F.params.reverse (motiveCtx f F l) := by
  unfold motiveCtx
  rw [motives_bound, endCtx_bound]
  have e := RenTyped.over F.params.reverse ((motiveTele f F l 0 F.members).map Entry.type).reverse
  rw [List.length_reverse, List.length_map, motive_length] at e
  exact e

/-- motive variables are available after an arbitrary list of fields. -/
theorem field_move (f F l args) :
    RenTyped (· + args.length) (motiveCtx f F l) (fieldCtx f F l args) := by
  have e := RenTyped.over (motiveCtx f F l)
    ((fieldBinders f F.params.length F.members.length [] 0 args).map Prod.snd).reverse
  rw [List.length_reverse, List.length_map, fieldBinders_length] at e
  exact e

/-- splitting field binders records exactly the flags of the first part. -/
theorem fieldBinders_split (f p m : Nat) (before rest : List Arg) :
    fieldBinders f p m [] 0 (before ++ rest) =
      fieldBinders f p m [] 0 before ++
        fieldBinders f p m (flagsOf before) (ordinals before) rest := by
  suffices ∀ flags n, fieldBinders f p m flags n (before ++ rest) =
      fieldBinders f p m flags n before ++
        fieldBinders f p m (flagsOf before ++ flags) (n + ordinals before) rest by
    simpa using this [] 0
  induction before with
  | nil => intros; rfl
  | cons a bs ih =>
      intro flags n
      cases a <;>
        simp [fieldBinders, ih, flagsOf, ordinals, Arg.isOrdinary, List.filterMap_cons,
          Arg.ordinary?, Nat.add_comm, Nat.add_left_comm]

/-- one final field adds its own renamed binder. -/
theorem fieldCtx_snoc (f F l args a) :
    fieldCtx f F l (args ++ [a]) =
      (a.type f F.params.length (ordinals args)).rename (skip (flagsOf args) F.members.length) ::
      fieldCtx f F l args := by
  unfold fieldCtx
  rw [fieldBinders_split]
  simp [bindCtx, fieldBinders]

/-- ordinary variables retain their types when recursive fields and motives
are inserted. -/
theorem ordinary_move (f F l args) : RenTyped (skip (flagsOf args) F.members.length)
    (argContext F args) (fieldCtx f F l args) := by
  induction args using snoc_induction with
  | nil => exact motive_move f F l
  | append_singleton as a ih =>
      rw [fieldCtx_snoc, skip_snoc]
      cases a with
      | ordinary k t =>
          have e : argContext F (as ++ [.ordinary k t]) = t :: argContext F as := by
            simp [argContext, Arg.ordinary?]
          rw [e]
          exact ih.up t
      | recursive k ds j ix =>
          have e : argContext F (as ++ [.recursive k ds j ix]) = argContext F as := by
            simp [argContext, Arg.ordinary?]
          rw [e]
          exact ih.comp (s := Nat.succ) (fun _ _ v => .there v)

/-- a variable spine renamed by a shift is again a variable spine. -/
theorem rename_vars {r : Ren} {n start dest : Nat}
    (eq : ∀ i, i < n → r (start + i) = dest + i) :
    (varSpine n start).rename r = varSpine n dest := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [varSpine, varSpine, Tm.rename, Tm.rename, eq n (by omega), ih (by
        intro i hi; exact eq _ (by omega))]

/-- selecting one of the motive variables. -/
theorem get_vars {j n : Nat} (h : j < n) (k : Nat) :
    (varSpine n k).get j = some (.var (k + (n - 1 - j))) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
      cases j with
      | zero => rfl
      | succ j =>
          rw [varSpine, Tm.get, ih (by omega)]
          congr 3
          omega

end LambdaP.Full
