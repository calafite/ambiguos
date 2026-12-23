/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Formation

/-!
# selecting and applying motives at related indices
-/

namespace LambdaP.Full

variable {S : Signature} {Γ : Ctx} {F : Family} {M : Member}

/-- the motive telescope binds every entry. -/
theorem motives_bound (f F l j ms) :
    motiveTele f F l j ms = bound ((motiveTele f F l j ms).map Entry.type) := by
  induction ms generalizing j with
  | nil => rfl
  | cons M ms ih =>
      simp only [motiveTele, List.map_cons, bound, List.cons.injEq]
      exact ⟨trivial, ih _⟩

/-- the spine of motives acts as a substitution on the motive context. -/
theorem Judg.motive_sub {f l ms σ Δ} (d : Judg S Γ (.fields ms (motiveTele f F l 0 F.members) σ))
    (h : SubTyped S σ F.params.reverse Γ) (ctx : Δ = motiveCtx f F l) :
    SubTyped S (ms.spineSub σ) Δ Γ := by
  subst Δ
  unfold motiveCtx
  rw [motives_bound] at d ⊢
  rw [endCtx_bound]
  exact d.bound_sub h

/-- the equality of motive spines acts on all the bound variables. -/
theorem Judg.motive_subEq {f l ms ms' σ τ}
    (d : Judg S Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) σ))
    (h : SubEqual S σ τ F.params.reverse Γ) :
    SubEqual S (ms.spineSub σ) (ms'.spineSub τ) (motiveCtx f F l) Γ := by
  unfold motiveCtx
  rw [motives_bound] at d ⊢
  rw [endCtx_bound]
  exact d.bound_subEq h

/-- every typed spine is equal to itself. -/
theorem Judg.fields_refl {s es b} (d : Judg S Γ (.fields s es b)) :
    Judg S Γ (.fieldsEqual s s es b) := by
  induction es generalizing s b with
  | nil => cases d; exact .nilEq
  | cons t ts ih =>
      cases d with
      | cons a rest => exact .consEq (.reflexive a) (ih rest)

/-- selection from an equality of motives gives the right motive at the
same position and an equality at the original parameters. -/
theorem Judg.select_motive {f l ms ms' σ j m}
    (d : Judg S Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) σ))
    (member : F.members[j]? = some M) (get : ms.get j = some m) :
    ∃ m', ms'.get j = some m' ∧ Judg S Γ (.equal m m' ((motiveType f F j M l).subst σ)) := by
  suffices ∀ (members : List Member) (k : Nat) (b : Sub) (s t : Tm) (i : Nat),
      (∀ n, b (n + k) = σ n) →
      Judg S Γ (.fieldsEqual s t (motiveTele f F l k members) b) →
      members[i]? = some M → s.get i = some m →
      ∃ m', t.get i = some m' ∧
        Judg S Γ (.equal m m' ((motiveType f F (k + i) M l).subst σ)) by
    simpa using this _ 0 σ _ _ _ (fun _ => rfl) d member get
  intro members
  induction members with
  | nil => intros; simp_all
  | cons N ns ih =>
      intro k b s t i base spine mem got
      cases spine with
      | consEq eq rest =>
          cases i with
          | zero =>
              cases mem; cases got
              refine ⟨_, rfl, ?_⟩
              simp only [Tm.subst_rename, funext base] at eq
              exact eq
          | succ i =>
              rw [show k + (i + 1) = k + 1 + i by omega]
              refine ih (k + 1) _ _ _ i ?_ rest mem got
              intro n
              exact base n

/-- typed selection reads the binder at its original type. -/
theorem Judg.motive_at {f l ms σ j m}
    (d : Judg S Γ (.fields ms (motiveTele f F l 0 F.members) σ))
    (member : F.members[j]? = some M) (get : ms.get j = some m) :
    Judg S Γ (.typed m ((motiveType f F j M l).subst σ)) := by
  suffices ∀ (members : List Member) (k : Nat) (b : Sub) (s : Tm) (i : Nat),
      (∀ n, b (n + k) = σ n) → Judg S Γ (.fields s (motiveTele f F l k members) b) →
      members[i]? = some M → s.get i = some m →
      Judg S Γ (.typed m ((motiveType f F (k + i) M l).subst σ)) by
    simpa using this _ 0 σ _ _ (fun _ => rfl) d member get
  intro members
  induction members with
  | nil => intro _ _ _ _ _ _ mem; cases mem
  | cons N ns ih =>
      intro k b s i base spine mem got
      cases spine with
      | cons a rest =>
          cases i with
          | zero =>
              cases mem; cases got
              simp only [Tm.subst_rename, funext base] at a
              exact a
          | succ i =>
              rw [show k + (i + 1) = k + 1 + i by omega]
              refine ih (k + 1) _ _ i ?_ rest mem got
              exact fun n => base n

/-- a product over a domain telescope takes the corresponding arguments. -/
theorem Judg.apps_type {ds : List (Bool × Tm)} {s σ t b}
    (fn : Judg S Γ (.typed t ((pis ds b).subst σ)))
    (args : Judg S Γ (.fields s (bound (ds.map Prod.snd)) σ)) :
    Judg S Γ (.typed (apps t (ds.map Prod.fst) s) (b.subst (s.spineSub σ))) := by
  induction ds generalizing s σ t with
  | nil => cases args; exact fn
  | cons a ds ih =>
      obtain ⟨k, A⟩ := a
      cases args with
      | cons x rest =>
          have applied := Judg.app (k := k) (A := A.subst σ)
            (B := (pis ds b).subst σ.up) fn x
          rw [Tm.subst_up_inst] at applied
          exact ih applied rest

/-- application through the index telescope of a motive. -/
theorem Judg.apply_indices {ts : List Tm} {s σ t b}
    (fn : Judg S Γ (.typed t ((pis (ts.map fun A => (true, A)) b).subst σ)))
    (args : Judg S Γ (.fields s (bound ts) σ)) :
    Judg S Γ (.typed (apps t [] s) (b.subst (s.spineSub σ))) := by
  induction ts generalizing s σ t with
  | nil => cases args; exact fn
  | cons A ts ih =>
      cases args with
      | cons x rest =>
          have applied := Judg.app (k := true) (A := A.subst σ)
            (B := (pis (ts.map fun T => (true, T)) b).subst σ.up) fn x
          rw [Tm.subst_up_inst] at applied
          have out := ih applied rest
          exact out

/-- equality is preserved through all index applications. -/
theorem Judg.indices_congr {ts : List Tm} {s s' σ t t' b}
    (fn : Judg S Γ (.equal t t' ((pis (ts.map fun A => (true, A)) b).subst σ)))
    (args : Judg S Γ (.fieldsEqual s s' (bound ts) σ)) :
    Judg S Γ (.equal (apps t [] s) (apps t' [] s') (b.subst (s.spineSub σ))) := by
  induction ts generalizing s s' σ t t' with
  | nil => cases args; exact fn
  | cons A ts ih =>
      cases args with
      | consEq x rest =>
          have applied := Judg.appCong (k := true) (A := A.subst σ)
            (B := (pis (ts.map fun T => (true, T)) b).subst σ.up) fn x
          rw [Tm.subst_up_inst] at applied
          have out := ih applied rest
          exact out

/-- the major premise of an instantiated motive has exactly the given
parameters and indices. -/
theorem motive_major {p ix f j l}
    (params : Judg S Γ (.fields p (bound F.params) blank))
    (indices : Judg S Γ (.fields ix (bound M.indices) (p.spineSub blank))) :
    (Tm.pi true (.data f j (varSpine F.params.length M.indices.length)
        (varSpine M.indices.length 0)) (.sort l)).subst (ix.spineSub (p.spineSub blank)) =
      .pi true (.data f j p ix) (.sort l) := by
  simp only [Tm.subst]
  rw [← indices.bound_length, ← params.bound_length, Tm.spine_offset indices.isSpine,
    Tm.spine_vars params.isSpine, Tm.spine_vars indices.isSpine]

/-- the result of an eliminator lives at the motive level. -/
theorem Judg.motive_result {p ix ms f j l m s} (mem : F.members[j]? = some M)
    (get : ms.get j = some m)
    (params : Judg S Γ (.fields p (bound F.params) blank))
    (motives : Judg S Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (indices : Judg S Γ (.fields ix (bound M.indices) (p.spineSub blank)))
    (major : Judg S Γ (.typed s (.data f j p ix))) :
    Judg S Γ (.typed (.app true (apps m [] ix) s) (.sort l)) := by
  have atIndex := (motives.motive_at mem get).apply_indices indices
  rw [motive_major params indices] at atIndex
  exact .app (B := .sort l) atIndex major

end LambdaP.Full
