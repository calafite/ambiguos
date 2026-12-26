/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Metatheory

/-!
# weakening, substitution and functionality of the judgements
-/

namespace LambdaP.Full

variable {Sg : Signature}

/-- a renaming which moves every variable of one context to one of another. -/
def RenTyped (r : Ren) (Γ Δ : Ctx) : Prop :=
  ∀ n A, Lookup Γ n A → Lookup Δ (r n) (A.rename r)

/-- a judgement form after renaming. -/
def Form.rename (r : Ren) : Form → Form
  | .typed t A => .typed (t.rename r) (A.rename r)
  | .equal t u A => .equal (t.rename r) (u.rename r) (A.rename r)
  | .fields s es b => .fields (s.rename r) es (fun n => (b n).rename r)
  | .fieldsEqual s s' es b =>
      .fieldsEqual (s.rename r) (s'.rename r) es (fun n => (b n).rename r)

/-- renaming the base of a spine judgement under one more member. -/
theorem base_rename (r : Ren) (a : Tm) (b : Sub) (binds : Bool) :
    (fun n => ((if binds then Sub.cons a b else b) n).rename r) =
      (if binds then Sub.cons (a.rename r) (fun n => (b n).rename r)
        else fun n => (b n).rename r) := by
  cases binds with
  | true => funext n; cases n <;> rfl
  | false => rfl

/-- substituting in the base of a spine judgement under one more member. -/
theorem base_subst (σ : Sub) (a : Tm) (b : Sub) (binds : Bool) :
    (fun n => ((if binds then Sub.cons a b else b) n).subst σ) =
      (if binds then Sub.cons (a.subst σ) (fun n => (b n).subst σ)
        else fun n => (b n).subst σ) := by
  cases binds with
  | true => funext n; cases n <;> rfl
  | false => rfl

/-- a typed renaming under one binder. -/
theorem RenTyped.up {r Γ Δ} (h : RenTyped r Γ Δ) (A : Tm) :
    RenTyped r.up (A :: Γ) (A.rename r :: Δ) := by
  intro n B found
  cases found with
  | here => rw [Tm.shift_rename]; exact .here
  | there deeper => rw [Tm.shift_rename]; exact .there (h _ _ deeper)

/-- **weakening and renaming** preserve every judgement. -/
theorem Judg.rename {Γ J} (d : Judg Sg Γ J) :
    ∀ {Δ r}, RenTyped r Γ Δ → Judg Sg Δ (J.rename r) := by
  induction d <;> intro Δ r h <;> simp only [Form.rename, Tm.rename] at *
  case nil => exact .nil
  case nilEq => exact .nilEq
  case cons e es base _ _ iha ihs =>
    refine .cons ?_ ?_
    · rw [← Tm.rename_subst]; exact iha h
    · rw [← base_rename]; exact ihs h
  case consEq e es base _ _ iha ihs =>
    refine .consEq ?_ ?_
    · rw [← Tm.rename_subst]; exact iha h
    · rw [← base_rename]; exact ihs h
  case var found => exact .var (h _ _ found)
  case sort => exact .sort
  case pi _ _ ihA ihB => exact .pi (ihA h) (ihB (h.up _))
  case lam _ _ _ ihA ihB ihb => exact .lam (ihA h) (ihB (h.up _)) (ihb (h.up _))
  case app _ _ ihf iha => rw [Tm.rename_inst]; exact .app (ihf h) (iha h)
  case letE _ _ _ ihA iha ihb =>
    rw [Tm.rename_inst]; exact .letE (ihA h) (iha h) (ihb (h.up _))
  case void => exact .void
  case abort _ _ ihA ihe => exact .abort (ihA h) (ihe h)
  case id _ _ _ ihA ihx ihy => exact .id (ihA h) (ihx h) (ihy h)
  case refl _ _ ihA ihx => exact .refl (ihA h) (ihx h)
  case jElim _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.shift_rename, Ren.up] at motive
    exact .jElim (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case litTy => exact .litTy
  case lit => exact .lit
  case prim found _ result iha _ =>
    rw [instSpine_rename]; exact .prim found (iha h) result
  case const found cA cb dA db _ _ =>
    rw [closed_rename cA]; exact .const found cA cb dA db
  case data found member _ _ targets params small types uses ihp ihix
      _ _ _ =>
    refine .data found member (ihp h) ?_ targets params small types uses
    rw [show (p : Tm) → (p.rename r).spineSub blank =
        fun n => (p.spineSub blank n).rename r from fun p => (spineSub_rename r p blank).symm]
    exact ihix h
  case con found member ctor _ _ _ ihp iha ihty =>
    have type := ihty h
    simp only [resultIndices_rename] at type ⊢
    refine .con found member ctor (ihp h) ?_ type
    rw [show (p : Tm) → (p.rename r).spineSub blank =
        fun n => (p.spineSub blank n).rename r from fun p => (spineSub_rename r p blank).symm]
    exact iha h
  case elim found member motive _ _ _ _ _ ihp ihms ihhs ihix ihs =>
    rw [apps_rename]
    have motives := ihms h
    rw [spineSub_rename] at motives
    have methods := ihhs h
    rw [spineSub_rename, spineSub_rename] at methods
    have indices := ihix h
    rw [spineSub_rename] at indices
    exact .elim found member (get_rename r _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case split found member motive _ _ _ _ _ ihp ihms ihhs ihix ihs =>
    rw [apps_rename]
    have motives := ihms h
    rw [spineSub_rename] at motives
    have methods := ihhs h
    rw [spineSub_rename, spineSub_rename] at methods
    have indices := ihix h
    rw [spineSub_rename] at indices
    exact .split found member (get_rename r _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case conv _ _ iht ihAB => exact .conv (iht h) (ihAB h)
  case reflexive _ ih => exact .reflexive (ih h)
  case symm _ ih => exact .symm (ih h)
  case trans _ _ ih₁ ih₂ => exact .trans (ih₁ h) (ih₂ h)
  case convEq _ _ iht ihAB => exact .convEq (iht h) (ihAB h)
  case piCong _ _ ihA ihB => exact .piCong (ihA h) (ihB (h.up _))
  case lamCong _ _ _ ihA ihB ihb => exact .lamCong (ihA h) (ihB (h.up _)) (ihb (h.up _))
  case appCong _ _ ihf iha => rw [Tm.rename_inst]; exact .appCong (ihf h) (iha h)
  case letCong _ _ _ ihA iha ihb =>
    rw [Tm.rename_inst]; exact .letCong (ihA h) (iha h) (ihb (h.up _))
  case abortCong _ _ ihA ihe => exact .abortCong (ihA h) (ihe h)
  case idCong _ _ _ ihA ihx ihy => exact .idCong (ihA h) (ihx h) (ihy h)
  case reflCong _ _ ihA ihx => exact .reflCong (ihA h) (ihx h)
  case jCong _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.shift_rename, Ren.up] at motive
    exact .jCong (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case primCong found _ result iha _ =>
    rw [instSpine_rename]; exact .primCong found (iha h) result
  case dataCong found member _ _ _ ihp ihix ihty =>
    refine .dataCong found member (ihp h) ?_ (ihty h)
    have out := ihix h
    rw [spineSub_rename] at out; exact out
  case conCong found member ctor _ _ _ ihp iha ihty =>
    have type := ihty h
    simp only [resultIndices_rename] at type ⊢
    refine .conCong found member ctor (ihp h) ?_ type
    have out := iha h
    rw [spineSub_rename] at out; exact out
  case elimCong found member motive _ _ _ _ _ ihp ihms ihhs ihix ihs =>
    rw [apps_rename]
    have motives := ihms h
    rw [spineSub_rename] at motives
    have methods := ihhs h
    rw [spineSub_rename, spineSub_rename] at methods
    have indices := ihix h
    rw [spineSub_rename] at indices
    exact .elimCong found member (get_rename r _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case splitCong found member motive _ _ _ _ _ ihp ihms ihhs ihix ihs =>
    rw [apps_rename]
    have motives := ihms h
    rw [spineSub_rename] at motives
    have methods := ihhs h
    rw [spineSub_rename, spineSub_rename] at methods
    have indices := ihix h
    rw [spineSub_rename] at indices
    exact .splitCong found member (get_rename r _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case beta _ _ _ _ ihA ihB ihb iha =>
    rw [Tm.rename_inst, Tm.rename_inst]
    exact .beta (ihA h) (ihB (h.up _)) (ihb (h.up _)) (iha h)
  case zeta _ _ _ ihA iha ihb =>
    rw [Tm.rename_inst, Tm.rename_inst]; exact .zeta (ihA h) (iha h) (ihb (h.up _))
  case jRefl _ _ ih₁ ih₂ => exact .jRefl (ih₁ h) (ih₂ h)
  case splitElim _ _ ih₁ ih₂ => exact .splitElim (ih₁ h) (ih₂ h)
  case call op fits _ ih =>
    have app := ih h
    rw [apps_rename] at app
    exact .call op (fits.rename r) app
  case callCong op fits fits' _ ih =>
    have app := ih h
    rw [apps_rename, apps_rename] at app
    exact .callCong op (fits.rename r) (fits'.rename r) app
  case callApps op fits _ ih =>
    have app := ih h
    rw [apps_rename] at app ⊢
    exact .callApps op (fits.rename r) app
  case litCaseBranch branches _ found _ ih₁ ih₂ =>
    refine .litCaseBranch (branches.rename r) (ih₁ h) ?_ (ih₂ h)
    rw [find_rename r _ branches, found]; rfl
  case litCaseFallback branches _ found _ ih₁ ih₂ =>
    refine .litCaseFallback (branches.rename r) (ih₁ h) ?_ (ih₂ h)
    rw [find_rename r _ branches, found]; rfl
  case primCompute found entry ca cout spine _ result _ iha _ ihout =>
    have out := ihout h
    rw [instSpine_rename] at out ⊢
    rw [closed_rename ca, closed_rename cout] at out ⊢
    refine .primCompute found entry ca cout spine ?_ result out
    have args := iha h
    rw [closed_rename ca] at args
    exact args
  case unfold found cA cb dA db _ _ =>
    rw [closed_rename cA, closed_rename cb]; exact .unfold found cA cb dA db
  case iota found member ctor method ps as_ _ _ ih₁ ih₂ =>
    rw [elimReduct_rename r _ _ _ _ _ _ _ _ ps as_]
    have two := ih₂ h
    rw [elimReduct_rename r _ _ _ _ _ _ _ _ ps as_] at two
    exact .iota found member ctor (get_rename r _ _ _ method) (ps.rename r) (as_.rename r)
      (ih₁ h) two
  case litCase branches _ _ _ _ ihP ihb ihd ihs =>
    refine .litCase (branches.rename r) (ihP h) (fun v body f => ?_) (fun v f => ?_) (ihs h)
    · rw [find_rename r _ branches, Option.map_eq_some_iff] at f
      obtain ⟨b₀, f₀, rfl⟩ := f
      exact ihb v b₀ f₀ h
    · rw [find_rename r _ branches, Option.map_eq_none_iff] at f
      exact ihd v f h
  case litCaseCong left right _ same _ _ _ ihP ihb ihd ihs =>
    refine .litCaseCong (left.rename r) (right.rename r) (ihP h) (fun v => ?_)
      (fun v body body' f f' => ?_) (fun v f => ?_) (ihs h)
    · rw [find_rename r _ left, find_rename r _ right, Option.isSome_map, Option.isSome_map]
      exact same v
    · rw [find_rename r _ left, Option.map_eq_some_iff] at f
      rw [find_rename r _ right, Option.map_eq_some_iff] at f'
      obtain ⟨b₀, f₀, rfl⟩ := f
      obtain ⟨b₁, f₁, rfl⟩ := f'
      exact ihb v b₀ b₁ f₀ f₁ h
    · rw [find_rename r _ left, Option.map_eq_none_iff] at f
      exact ihd v f h

/-- the members of a typed spine form a spine. -/
theorem Judg.spine {Γ J} (d : Judg Sg Γ J) :
    (∀ s es b, J = .fields s es b → s.IsSpine) ∧
      (∀ s s' es b, J = .fieldsEqual s s' es b → s.IsSpine ∧ s'.IsSpine) := by
  induction d
  case nil => exact ⟨fun _ _ _ e => by cases e; trivial, fun _ _ _ _ e => by cases e⟩
  case nilEq => exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ _ e => by cases e; exact ⟨trivial, trivial⟩⟩
  case cons _ _ _ ih =>
    refine ⟨fun _ _ _ e => ?_, fun _ _ _ _ e => by cases e⟩
    cases e
    have rest := ih.1 _ _ _ rfl
    exact rest
  case consEq _ _ _ ih =>
    refine ⟨fun _ _ _ e => (by cases e), fun _ _ _ _ e => ?_⟩
    cases e
    have rest := ih.2 _ _ _ _ rfl
    exact rest
  all_goals exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩

/-- a typed spine is a spine. -/
theorem Judg.isSpine {Γ s es b} (d : Judg Sg Γ (.fields s es b)) : s.IsSpine :=
  (Judg.spine d).1 _ _ _ rfl

/-- a substitution which sends every variable to a term of its type. -/
def SubTyped (Sg : Signature) (σ : Sub) (Γ Δ : Ctx) : Prop :=
  ∀ n A, Lookup Γ n A → Judg Sg Δ (.typed (σ n) (A.subst σ))

/-- a judgement form after substitution. -/
def Form.subst (σ : Sub) : Form → Form
  | .typed t A => .typed (t.subst σ) (A.subst σ)
  | .equal t u A => .equal (t.subst σ) (u.subst σ) (A.subst σ)
  | .fields s es b => .fields (s.subst σ) es (fun n => (b n).subst σ)
  | .fieldsEqual s s' es b =>
      .fieldsEqual (s.subst σ) (s'.subst σ) es (fun n => (b n).subst σ)

/-- weakening a typed term. -/
theorem Judg.weaken {Γ t A} (d : Judg Sg Γ (.typed t A)) (B : Tm) :
    Judg Sg (B :: Γ) (.typed t.shift A.shift) :=
  Judg.rename d (r := Nat.succ) fun _ _ found => .there found

/-- a typed substitution under one binder. -/
theorem SubTyped.up {σ Γ Δ} (h : SubTyped Sg σ Γ Δ) (A : Tm) :
    SubTyped Sg σ.up (A :: Γ) (A.subst σ :: Δ) := by
  intro n B found
  cases found with
  | here => rw [Tm.shift_subst_up]; exact .var .here
  | there deeper => rw [Tm.shift_subst_up]; exact (h _ _ deeper).weaken _

/-- **substitution** preserves every judgement. -/
theorem Judg.subst {Γ J} (d : Judg Sg Γ J) :
    ∀ {Δ σ}, SubTyped Sg σ Γ Δ → Judg Sg Δ (J.subst σ) := by
  induction d <;> intro Δ σ h <;> simp only [Form.subst, Tm.subst] at *
  case nil => exact .nil
  case nilEq => exact .nilEq
  case cons e es base _ _ iha ihs =>
    refine .cons ?_ ?_
    · rw [← Tm.subst_subst]; exact iha h
    · rw [← base_subst]; exact ihs h
  case consEq e es base _ _ iha ihs =>
    refine .consEq ?_ ?_
    · rw [← Tm.subst_subst]; exact iha h
    · rw [← base_subst]; exact ihs h
  case var found => exact h _ _ found
  case sort => exact .sort
  case pi _ _ ihA ihB => exact .pi (ihA h) (ihB (h.up _))
  case lam _ _ _ ihA ihB ihb => exact .lam (ihA h) (ihB (h.up _)) (ihb (h.up _))
  case app _ _ ihf iha => rw [Tm.subst_inst]; exact .app (ihf h) (iha h)
  case letE _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst]; exact .letE (ihA h) (iha h) (ihb (h.up _))
  case void => exact .void
  case abort _ _ ihA ihe => exact .abort (ihA h) (ihe h)
  case id _ _ _ ihA ihx ihy => exact .id (ihA h) (ihx h) (ihy h)
  case refl _ _ ihA ihx => exact .refl (ihA h) (ihx h)
  case jElim _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.shift_subst_up] at motive
    exact .jElim (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case litTy => exact .litTy
  case lit => exact .lit
  case prim found args result iha _ =>
    rw [instSpine_subst _ _ _ args.isSpine]; exact .prim found (iha h) result
  case const found cA cb dA db _ _ =>
    rw [closed_subst cA]; exact .const found cA cb dA db
  case data found member dp _ targets params small types uses ihp ihix
      _ _ _ =>
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.isSpine] at indices
    exact .data found member (ihp h) indices targets params small types uses
  case con found member ctor dp da _ ihp iha ihty =>
    have type := ihty h
    have args := iha h
    rw [spineSub_subst' _ _ dp.isSpine] at args
    simp only [resultIndices_subst σ _ _ _ _ _ dp.isSpine da.isSpine] at type ⊢
    exact .con found member ctor (ihp h) args type
  case elim found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    rw [apps_subst σ _ dix.isSpine]
    have motives := ihms h
    rw [spineSub_subst' _ _ dp.isSpine] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ dms.isSpine, spineSub_subst' _ _ dp.isSpine] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.isSpine] at indices
    exact .elim found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case split found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    rw [apps_subst σ _ dix.isSpine]
    have motives := ihms h
    rw [spineSub_subst' _ _ dp.isSpine] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ dms.isSpine, spineSub_subst' _ _ dp.isSpine] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.isSpine] at indices
    exact .split found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case conv _ _ iht ihAB => exact .conv (iht h) (ihAB h)
  case reflexive _ ih => exact .reflexive (ih h)
  case symm _ ih => exact .symm (ih h)
  case trans _ _ ih₁ ih₂ => exact .trans (ih₁ h) (ih₂ h)
  case convEq _ _ iht ihAB => exact .convEq (iht h) (ihAB h)
  case piCong _ _ ihA ihB => exact .piCong (ihA h) (ihB (h.up _))
  case lamCong _ _ _ ihA ihB ihb => exact .lamCong (ihA h) (ihB (h.up _)) (ihb (h.up _))
  case appCong _ _ ihf iha => rw [Tm.subst_inst]; exact .appCong (ihf h) (iha h)
  case letCong _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst]; exact .letCong (ihA h) (iha h) (ihb (h.up _))
  case abortCong _ _ ihA ihe => exact .abortCong (ihA h) (ihe h)
  case idCong _ _ _ ihA ihx ihy => exact .idCong (ihA h) (ihx h) (ihy h)
  case reflCong _ _ ihA ihx => exact .reflCong (ihA h) (ihx h)
  case jCong _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.shift_subst_up] at motive
    exact .jCong (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case primCong found args result iha _ =>
    rw [instSpine_subst _ _ _ ((Judg.spine args).2 _ _ _ _ rfl).1]
    exact .primCong found (iha h) result
  case dataCong found member dp _ _ ihp ihix ihty =>
    have indices := ihix h
    rw [spineSub_subst' _ _ ((Judg.spine dp).2 _ _ _ _ rfl).1] at indices
    exact .dataCong found member (ihp h) indices (ihty h)
  case conCong found member ctor dp da _ ihp iha ihty =>
    have ps := ((Judg.spine dp).2 _ _ _ _ rfl).1
    have as_ := ((Judg.spine da).2 _ _ _ _ rfl).1
    have type := ihty h
    have args := iha h
    rw [spineSub_subst' _ _ ps] at args
    simp only [resultIndices_subst σ _ _ _ _ _ ps as_] at type ⊢
    exact .conCong found member ctor (ihp h) args type
  case elimCong found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    have ps := ((Judg.spine dp).2 _ _ _ _ rfl).1
    have mss := ((Judg.spine dms).2 _ _ _ _ rfl).1
    rw [apps_subst σ _ ((Judg.spine dix).2 _ _ _ _ rfl).1]
    have motives := ihms h
    rw [spineSub_subst' _ _ ps] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ mss, spineSub_subst' _ _ ps] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ ps] at indices
    exact .elimCong found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices
      (ihs h)
  case splitCong found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    have ps := ((Judg.spine dp).2 _ _ _ _ rfl).1
    have mss := ((Judg.spine dms).2 _ _ _ _ rfl).1
    rw [apps_subst σ _ ((Judg.spine dix).2 _ _ _ _ rfl).1]
    have motives := ihms h
    rw [spineSub_subst' _ _ ps] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ mss, spineSub_subst' _ _ ps] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ ps] at indices
    exact .splitCong found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices
      (ihs h)
  case beta _ _ _ _ ihA ihB ihb iha =>
    rw [Tm.subst_inst, Tm.subst_inst]
    exact .beta (ihA h) (ihB (h.up _)) (ihb (h.up _)) (iha h)
  case zeta _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst, Tm.subst_inst]; exact .zeta (ihA h) (iha h) (ihb (h.up _))
  case jRefl _ _ ih₁ ih₂ => exact .jRefl (ih₁ h) (ih₂ h)
  case splitElim _ _ ih₁ ih₂ => exact .splitElim (ih₁ h) (ih₂ h)
  case call op fits _ ih =>
    have app := ih h
    rw [apps_subst σ _ fits.isSpine] at app
    exact .call op (fits.subst σ) app
  case callCong op fits fits' _ ih =>
    have app := ih h
    rw [apps_subst σ _ fits.isSpine, apps_subst σ _ fits'.isSpine] at app
    exact .callCong op (fits.subst σ) (fits'.subst σ) app
  case callApps op fits _ ih =>
    have app := ih h
    rw [apps_subst σ _ fits.isSpine] at app ⊢
    exact .callApps op (fits.subst σ) app
  case litCaseBranch branches _ found _ ih₁ ih₂ =>
    refine .litCaseBranch (branches.subst σ) (ih₁ h) ?_ (ih₂ h)
    rw [find_subst σ _ branches, found]; rfl
  case litCaseFallback branches _ found _ ih₁ ih₂ =>
    refine .litCaseFallback (branches.subst σ) (ih₁ h) ?_ (ih₂ h)
    rw [find_subst σ _ branches, found]; rfl
  case primCompute found entry ca cout spine args result _ iha _ ihout =>
    have out := ihout h
    rw [instSpine_subst _ _ _ spine] at out ⊢
    rw [closed_subst ca, closed_subst cout] at out ⊢
    refine .primCompute found entry ca cout spine ?_ result out
    have a' := iha h
    rw [closed_subst ca] at a'
    exact a'
  case unfold found cA cb dA db _ _ =>
    rw [closed_subst cA, closed_subst cb]; exact .unfold found cA cb dA db
  case iota found member ctor method ps as_ _ _ ih₁ ih₂ =>
    rw [elimReduct_subst σ _ _ _ _ _ _ _ _ ps as_]
    have two := ih₂ h
    rw [elimReduct_subst σ _ _ _ _ _ _ _ _ ps as_] at two
    exact .iota found member ctor (get_subst σ _ _ _ method) (ps.subst σ) (as_.subst σ)
      (ih₁ h) two
  case litCase branches _ _ _ _ ihP ihb ihd ihs =>
    refine .litCase (branches.subst σ) (ihP h) (fun v body f => ?_) (fun v f => ?_) (ihs h)
    · rw [find_subst σ _ branches, Option.map_eq_some_iff] at f
      obtain ⟨b₀, f₀, rfl⟩ := f
      exact ihb v b₀ f₀ h
    · rw [find_subst σ _ branches, Option.map_eq_none_iff] at f
      exact ihd v f h
  case litCaseCong left right _ same _ _ _ ihP ihb ihd ihs =>
    refine .litCaseCong (left.subst σ) (right.subst σ) (ihP h) (fun v => ?_)
      (fun v body body' f f' => ?_) (fun v f => ?_) (ihs h)
    · rw [find_subst σ _ left, find_subst σ _ right, Option.isSome_map, Option.isSome_map]
      exact same v
    · rw [find_subst σ _ left, Option.map_eq_some_iff] at f
      rw [find_subst σ _ right, Option.map_eq_some_iff] at f'
      obtain ⟨b₀, f₀, rfl⟩ := f
      obtain ⟨b₁, f₁, rfl⟩ := f'
      exact ihb v b₀ b₁ f₀ f₁ h
    · rw [find_subst σ _ left, Option.map_eq_none_iff] at f
      exact ihd v f h

/-- two substitutions which give equal terms for every variable. -/
def SubEqual (Sg : Signature) (σ τ : Sub) (Γ Δ : Ctx) : Prop :=
  ∀ n A, Lookup Γ n A → Judg Sg Δ (.equal (σ n) (τ n) (A.subst σ))

/-- equal substitutions under one binder. -/
theorem SubEqual.up {σ τ Γ Δ} (h : SubEqual Sg σ τ Γ Δ) (A : Tm) :
    SubEqual Sg σ.up τ.up (A :: Γ) (A.subst σ :: Δ) := by
  intro n B found
  cases found with
  | here => rw [Tm.shift_subst_up]; exact .reflexive (.var .here)
  | there deeper =>
      rw [Tm.shift_subst_up]
      exact Judg.rename (h _ _ deeper) (r := Nat.succ) fun _ _ f => .there f

/-- what functionality says of a judgement. -/
def Functional (Sg : Signature) (_Γ Δ : Ctx) (σ τ : Sub) : Form → Prop
  | .typed t A => Judg Sg Δ (.equal (t.subst σ) (t.subst τ) (A.subst σ))
  | .fields s es b =>
      Judg Sg Δ (.fieldsEqual (s.subst σ) (s.subst τ) es (fun n => (b n).subst σ))
  | _ => True

/-- **functionality**: equal substitutions give equal results. -/
theorem Judg.functional {Γ J} (d : Judg Sg Γ J) :
    ∀ {Δ σ τ}, SubTyped Sg σ Γ Δ → SubEqual Sg σ τ Γ Δ → Functional Sg Γ Δ σ τ J := by
  induction d <;> intro Δ σ τ hs he <;> simp only [Functional, Tm.subst] at *
  case nil => exact .nilEq
  case cons e es base _ _ iha ihs =>
    refine .consEq ?_ ?_
    · rw [← Tm.subst_subst]; exact iha hs he
    · rw [← base_subst]; exact ihs hs he
  case var found => exact he _ _ found
  case sort => exact .reflexive .sort
  case pi _ _ ihA ihB => exact .piCong (ihA hs he) (ihB (hs.up _) (he.up _))
  case lam dA dB db ihA ihB ihb =>
    exact .lamCong (ihA hs he) (dB.subst (hs.up _)) (ihb (hs.up _) (he.up _))
  case app _ _ ihf iha => rw [Tm.subst_inst]; exact .appCong (ihf hs he) (iha hs he)
  case letE _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst]
    exact .letCong (ihA hs he) (iha hs he) (ihb (hs.up _) (he.up _))
  case void => exact .reflexive .void
  case abort _ _ ihA ihe => exact .abortCong (ihA hs he) (ihe hs he)
  case id _ _ _ ihA ihx ihy => exact .idCong (ihA hs he) (ihx hs he) (ihy hs he)
  case refl _ _ ihA ihx => exact .reflCong (ihA hs he) (ihx hs he)
  case jElim _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP hs he
    simp only [Tm.shift_subst_up] at motive
    exact .jCong (ihA hs he) (ihx hs he) (ihy hs he) (ihq hs he) motive (ihd hs he)
  case litTy => exact .reflexive .litTy
  case lit => exact .reflexive .lit
  case prim found args result iha _ =>
    rw [instSpine_subst _ _ _ args.isSpine]; exact .primCong found (iha hs he) result
  case const found cA cb dA db _ _ =>
    rw [closed_subst cA]; exact .reflexive (.const found cA cb dA db)
  case data found member dp dix targets params small types uses ihp ihix
      _ _ _ =>
    have whole := (Judg.data found member dp dix targets params small types uses).subst hs
    have indices := ihix hs he
    rw [spineSub_subst' _ _ dp.isSpine] at indices
    exact .dataCong found member (ihp hs he) indices whole
  case con found member ctor dp da dty ihp iha _ =>
    have type := dty.subst hs
    have args := iha hs he
    rw [spineSub_subst' _ _ dp.isSpine] at args
    simp only [Form.subst, Tm.subst, resultIndices_subst σ _ _ _ _ _ dp.isSpine da.isSpine]
      at type ⊢
    exact .conCong found member ctor (ihp hs he) args type
  case elim found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    rw [apps_subst σ _ dix.isSpine]
    have motives := ihms hs he
    rw [spineSub_subst' _ _ dp.isSpine] at motives
    have methods := ihhs hs he
    rw [spineSub_subst' _ _ dms.isSpine, spineSub_subst' _ _ dp.isSpine] at methods
    have indices := ihix hs he
    rw [spineSub_subst' _ _ dp.isSpine] at indices
    exact .elimCong found member (get_subst σ _ _ _ motive) (ihp hs he) motives methods indices
      (ihs hs he)
  case split found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    rw [apps_subst σ _ dix.isSpine]
    have motives := ihms hs he
    rw [spineSub_subst' _ _ dp.isSpine] at motives
    have methods := ihhs hs he
    rw [spineSub_subst' _ _ dms.isSpine, spineSub_subst' _ _ dp.isSpine] at methods
    have indices := ihix hs he
    rw [spineSub_subst' _ _ dp.isSpine] at indices
    exact .splitCong found member (get_subst σ _ _ _ motive) (ihp hs he) motives methods indices
      (ihs hs he)
  case call op fits _ ih =>
    have app := ih hs he
    rw [apps_subst σ _ fits.isSpine, apps_subst τ _ fits.isSpine] at app
    exact .callCong op (fits.subst σ) (fits.subst τ) app
  case conv _ dAB iht _ => exact .convEq (iht hs he) (dAB.subst hs)
  case litCase P bs fallback s i branches dP db dd ds ihP ihb ihd ihs =>
    refine .litCaseCong (branches.subst σ) (branches.subst τ) (ihP hs he) (fun v => ?_)
      (fun v body body' f f' => ?_) (fun v f => ?_) (ihs hs he)
    · rw [find_subst σ _ branches, find_subst τ _ branches, Option.isSome_map,
        Option.isSome_map]
    · rw [find_subst σ _ branches, Option.map_eq_some_iff] at f
      rw [find_subst τ _ branches, Option.map_eq_some_iff] at f'
      obtain ⟨b₀, f₀, rfl⟩ := f
      obtain ⟨b₁, f₁, rfl⟩ := f'
      rw [f₀] at f₁
      cases f₁
      exact ihb v b₀ f₀ hs he
    · rw [find_subst σ _ branches, Option.map_eq_none_iff] at f
      exact ihd v f hs he
  all_goals trivial

end LambdaP.Full
