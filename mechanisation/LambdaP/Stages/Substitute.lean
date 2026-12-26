/-
author: Walter Linhares
created: 2026-12-24
modified: 2026-12-24
-/

import LambdaP.Stages.Unrolling

/-!
# substitution in the source calculus

renaming and substitution preserve the judgements of the source calculus, partial constants and run
proofs included. a partial constant has a closed type in every well-formed signature, and a run
proof speaks of a closed boolean, so both are unchanged. the other cases are those of the pure
target.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

variable {K : Calculus} {B : Base} {r : Stages} {Γ Δ : Ctx} {σ : Sub}

/-- every partial constant of a signature has a closed type. -/
def ClosedTypes (r : Stages) : Prop := ∀ {p d}, opaques r p = some d → d.type.Scoped 0

/-- the same fact with explicit arguments. -/
theorem ClosedTypes.apply (h : ClosedTypes r) (p : Nat) (d : Partial)
    (found : opaques r p = some d) : d.type.Scoped 0 := h found

/-- the partial constants of a well-formed signature have closed types. -/
theorem WellFormed.closedTypes (h : WellFormed K B r) : ClosedTypes r := by
  induction h with
  | base => intro _ _ no; cases no
  | total _ _ _ _ ih | block _ _ _ ih | fact _ _ _ _ _ ih => exact ih
  | partials _ _ _ check _ _ ih =>
    intro p d found
    simp only [opaques, Option.or_eq_some_iff] at found
    rcases found with here | ⟨_, old⟩
    · exact (check d (member_mem here).1).1.choose_spec.scoped
    · exact ih old

/-- **weakening and renaming** preserve every source judgement. -/
theorem Judge.rename {st : Stages} {Γ : Ctx} {J : Form} (d : Judge K B st Γ J) :
    ClosedTypes st → ∀ {Δ r}, RenTyped r Γ Δ → Judge K B st Δ (J.rename r) := by
  induction d <;> intro shut Δ r h <;> have declared := shut.apply <;>
    simp only [Form.rename, Tm.rename, shut, true_implies] at *
  case partialConst found => rw [closed_rename (declared _ _ found)]; exact .partialConst found
  case byRun scope typed closed code run small _ =>
    rw [closed_rename closed]; exact .byRun scope typed closed code run small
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
    exact .splitCong found member (get_rename r _ _ _ motive) (ihp h) motives methods indices
      (ihs h)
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

/-- a substitution which sends every variable to a source term of its type. -/
def Fills (K : Calculus) (B : Base) (r : Stages) (σ : Sub) (Γ Δ : Ctx) : Prop :=
  ∀ n A, Lookup Γ n A → Judge K B r Δ (.typed (σ n) (A.subst σ))

/-- a substitution out of the empty context needs no checks. -/
theorem Fills.empty : Fills K B r σ [] Γ := fun _ _ h => by cases h

/-- a typed substitution under one binder. -/
theorem Fills.up (h : Fills K B r σ Γ Δ) (types : ∀ p d, opaques r p = some d → d.type.Scoped 0)
    (A : Tm) :
    Fills K B r σ.up (A :: Γ) (A.subst σ :: Δ) := by
  intro n T found
  cases found with
  | here => rw [Tm.shift_subst_up]; exact .var .here
  | there deeper =>
    rw [Tm.shift_subst_up]
    exact (h _ _ deeper).rename (types _ _) (r := Nat.succ) fun _ _ f => .there f

/-- extends a substitution by one typed term. -/
theorem Fills.cons {a A : Tm} (h : Fills K B r σ Δ Γ)
    (ha : Judge K B r Γ (.typed a (A.subst σ))) : Fills K B r (Sub.cons a σ) (A :: Δ) Γ := by
  intro i T v
  cases v with
  | here => rw [Tm.shift_subst_cons]; exact ha
  | there w => rw [Tm.shift_subst_cons]; exact h _ _ w

/-- **substitution** preserves every source judgement. -/
theorem Judge.subst {st : Stages} {Γ : Ctx} {J : Form} (d : Judge K B st Γ J) :
    ClosedTypes st → ∀ {Δ σ}, Fills K B st σ Γ Δ → Judge K B st Δ (J.subst σ) := by
  induction d <;> intro shut Δ σ h <;> have declared := shut.apply <;>
    simp only [Form.subst, Tm.subst, shut, true_implies] at *
  case partialConst found => rw [closed_subst (declared _ _ found)]; exact .partialConst found
  case byRun scope typed closed code run small _ =>
    rw [closed_subst closed]; exact .byRun scope typed closed code run small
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
  case pi _ _ ihA ihB => exact .pi (ihA h) (ihB (h.up declared _))
  case lam _ _ _ ihA ihB ihb => exact .lam (ihA h) (ihB (h.up declared _)) (ihb (h.up declared _))
  case app _ _ ihf iha => rw [Tm.subst_inst]; exact .app (ihf h) (iha h)
  case letE _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst]; exact .letE (ihA h) (iha h) (ihb (h.up declared _))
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
    rw [instSpine_subst _ _ _ args.named.1]; exact .prim found (iha h) result
  case const found cA cb dA db _ _ =>
    rw [closed_subst cA]; exact .const found cA cb dA db
  case data found member dp _ targets params small types uses ihp ihix
      _ _ _ =>
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.named.1] at indices
    exact .data found member (ihp h) indices targets params small types uses
  case con found member ctor dp da _ ihp iha ihty =>
    have type := ihty h
    have args := iha h
    rw [spineSub_subst' _ _ dp.named.1] at args
    simp only [resultIndices_subst σ _ _ _ _ _ dp.named.1 da.named.1] at type ⊢
    exact .con found member ctor (ihp h) args type
  case elim found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    rw [apps_subst σ _ dix.named.1]
    have motives := ihms h
    rw [spineSub_subst' _ _ dp.named.1] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ dms.named.1, spineSub_subst' _ _ dp.named.1] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.named.1] at indices
    exact .elim found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case split found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    rw [apps_subst σ _ dix.named.1]
    have motives := ihms h
    rw [spineSub_subst' _ _ dp.named.1] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ dms.named.1, spineSub_subst' _ _ dp.named.1] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.named.1] at indices
    exact .split found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices (ihs h)
  case conv _ _ iht ihAB => exact .conv (iht h) (ihAB h)
  case reflexive _ ih => exact .reflexive (ih h)
  case symm _ ih => exact .symm (ih h)
  case trans _ _ ih₁ ih₂ => exact .trans (ih₁ h) (ih₂ h)
  case convEq _ _ iht ihAB => exact .convEq (iht h) (ihAB h)
  case piCong _ _ ihA ihB => exact .piCong (ihA h) (ihB (h.up declared _))
  case lamCong _ _ _ ihA ihB ihb =>
    exact .lamCong (ihA h) (ihB (h.up declared _)) (ihb (h.up declared _))
  case appCong _ _ ihf iha => rw [Tm.subst_inst]; exact .appCong (ihf h) (iha h)
  case letCong _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst]; exact .letCong (ihA h) (iha h) (ihb (h.up declared _))
  case abortCong _ _ ihA ihe => exact .abortCong (ihA h) (ihe h)
  case idCong _ _ _ ihA ihx ihy => exact .idCong (ihA h) (ihx h) (ihy h)
  case reflCong _ _ ihA ihx => exact .reflCong (ihA h) (ihx h)
  case jCong _ _ _ _ _ _ ihA ihx ihy ihq ihP ihd =>
    have motive := ihP h
    simp only [Tm.shift_subst_up] at motive
    exact .jCong (ihA h) (ihx h) (ihy h) (ihq h) motive (ihd h)
  case primCong found args result iha _ =>
    rw [instSpine_subst _ _ _ args.named.1]
    exact .primCong found (iha h) result
  case dataCong found member dp _ _ ihp ihix ihty =>
    have indices := ihix h
    rw [spineSub_subst' _ _ dp.named.1] at indices
    exact .dataCong found member (ihp h) indices (ihty h)
  case conCong found member ctor dp da _ ihp iha ihty =>
    have ps := dp.named.1
    have as_ := da.named.1
    have type := ihty h
    have args := iha h
    rw [spineSub_subst' _ _ ps] at args
    simp only [resultIndices_subst σ _ _ _ _ _ ps as_] at type ⊢
    exact .conCong found member ctor (ihp h) args type
  case elimCong found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    have ps := dp.named.1
    have mss := dms.named.1
    rw [apps_subst σ _ dix.named.1]
    have motives := ihms h
    rw [spineSub_subst' _ _ ps] at motives
    have methods := ihhs h
    rw [spineSub_subst' _ _ mss, spineSub_subst' _ _ ps] at methods
    have indices := ihix h
    rw [spineSub_subst' _ _ ps] at indices
    exact .elimCong found member (get_subst σ _ _ _ motive) (ihp h) motives methods indices
      (ihs h)
  case splitCong found member motive dp dms _ dix _ ihp ihms ihhs ihix ihs =>
    have ps := dp.named.1
    have mss := dms.named.1
    rw [apps_subst σ _ dix.named.1]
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
    exact .beta (ihA h) (ihB (h.up declared _)) (ihb (h.up declared _)) (iha h)
  case zeta _ _ _ ihA iha ihb =>
    rw [Tm.subst_inst, Tm.subst_inst]; exact .zeta (ihA h) (iha h) (ihb (h.up declared _))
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

end LambdaP.Full.Stages
