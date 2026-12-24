/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Source

/-!
# a typed term mentions only declared names

the rules of the source calculus look up every constant and every run fact. so two translations
which agree on the declared names agree on every typed term, erasure depends only on the declared
names, and a term typed in a prefix keeps its translation and its code in every later signature.
the same induction shows that every argument list of a typed term is a list.
-/

set_option autoImplicit false

namespace LambdaP.Full

/-- every constant satisfies the first predicate, every run fact the second, and every argument
list is a list. -/
def Tm.Uses (N K : Nat → Prop) : Tm → Prop
  | .pi _ a b | .lam _ a b | .app _ a b | .abort a b | .refl a b => a.Uses N K ∧ b.Uses N K
  | .letE _ t a b | .id t a b => t.Uses N K ∧ a.Uses N K ∧ b.Uses N K
  | .jElim a x p d y q =>
      a.Uses N K ∧ x.Uses N K ∧ p.Uses N K ∧ d.Uses N K ∧ y.Uses N K ∧ q.Uses N K
  | .litCase p bs d s => p.Uses N K ∧ bs.Uses N K ∧ d.Uses N K ∧ s.Uses N K
  | .prim _ a => a.IsSpine ∧ a.Uses N K
  | .call g _ a => N g ∧ a.IsSpine ∧ a.Uses N K
  | .const g => N g
  | .byRun i => K i
  | .data _ _ p ix => p.IsSpine ∧ p.Uses N K ∧ ix.IsSpine ∧ ix.Uses N K
  | .con _ _ _ p a => p.IsSpine ∧ p.Uses N K ∧ a.IsSpine ∧ a.Uses N K
  | .elim _ _ p ms hs ix s | .split _ _ p ms hs ix s =>
      (p.IsSpine ∧ p.Uses N K) ∧ (ms.IsSpine ∧ ms.Uses N K) ∧ (hs.IsSpine ∧ hs.Uses N K) ∧
        (ix.IsSpine ∧ ix.Uses N K) ∧ s.Uses N K
  | .cons a b | .branch _ a b => a.Uses N K ∧ b.Uses N K
  | _ => True

variable {N N' K K' : Nat → Prop} {κ κ' : Closing}

/-- larger predicates accept more terms. -/
theorem Tm.Uses.mono {t : Tm} (h : t.Uses N K) (hn : ∀ g, N g → N' g) (hk : ∀ i, K i → K' i) :
    t.Uses N' K' := by
  induction t <;> simp only [Tm.Uses] at * <;> grind

/-- an application to a full tuple uses the names of the function and of the tuple. -/
theorem Tm.Uses.apps_parts {s : Tm} : ∀ {f : Tm} {ks : List Bool}, s.IsSpine →
    (apps f ks s).Uses N K → f.Uses N K ∧ s.Uses N K := by
  induction s with
  | cons a t _ ih =>
      intro f ks spine h
      cases ks <;> obtain ⟨⟨hf, ha⟩, ht⟩ := ih spine h <;> exact ⟨hf, ha, ht⟩
  | nil => intro f ks _ h; cases ks <;> exact ⟨h, trivial⟩
  | _ => intro _ _ spine; exact spine.elim

/-- a branch table uses the names of its selectable branches. -/
theorem Tm.IsBranches.uses {bs : Tm} (h : bs.IsBranches)
    (bodies : ∀ v b, bs.find v = some b → b.Uses N K) : bs.Uses N K := by
  induction bs with
  | nil => trivial
  | branch v b rest _ ih =>
      refine ⟨bodies v b (by simp [Tm.find]), ih h.2 ?_⟩
      intro w a f
      have ne : v ≠ w := by
        intro e
        subst w
        rw [h.1] at f
        cases f
      exact bodies w a (by simp [Tm.find, ne, f])
  | _ => exact h.elim

/-- **translations which agree on the names of a term agree on the term.** -/
theorem Tm.close_congr {t : Tm} (h : t.Uses N K) (hn : ∀ g, N g → κ.name g = κ'.name g)
    (hk : ∀ i, K i → κ.fact i = κ'.fact i) : t.close κ = t.close κ' := by
  induction t <;> simp only [Tm.Uses, Tm.close] at * <;> grind

/-- a translation which keeps the names of a term keeps the term. -/
theorem Tm.Uses.fixed {t : Tm} (h : t.Uses N fun _ => False)
    (hn : ∀ g, N g → κ.name g = .const g) : Fixed κ t := by
  unfold Fixed
  induction t <;> simp only [Tm.Uses, Tm.close] at * <;> grind

/-- **erasure depends only on the families and on the names of the term.** -/
theorem eraseWith_congr {S S' : Signature} (fam : S.families = S'.families)
    {names names' : Nat → Name} {t : Tm} (h : t.Uses N K) (hn : ∀ g, N g → names g = names' g)
    (ρ : Layout) (m : Output) :
    eraseWith S names ρ m t = eraseWith S' names' ρ m t := by
  induction t generalizing ρ m <;> simp only [Tm.Uses] at h
  case lam k _ _ _ ih => cases k <;> cases m <;> simp only [eraseWith, ih h.2]
  case app k _ _ ihf iha => cases k <;> simp only [eraseWith, ihf h.1, iha h.2]
  case letE k _ _ _ _ iha ihb => cases k <;> simp only [eraseWith, iha h.2.1, ihb h.2.2]
  case const g => simp only [eraseWith, hn g h]
  case jElim ihd _ _ => simp only [eraseWith, ihd h.2.2.2.1]
  case litCase _ ihb ihd ihs => simp only [eraseWith, ihb h.2.1, ihd h.2.2.1, ihs h.2.2.2]
  case prim ih => simp only [eraseWith, ih h.2]
  case call ih => simp only [eraseWith, ih h.2.2]
  case con iha => simp only [eraseWith, iha h.2.2.2, fam]
  case elim ihh _ ihs => simp only [eraseWith, ihh h.2.2.1.2, ihs h.2.2.2.2]
  case split ihh _ ihs => simp only [eraseWith, ihh h.2.2.1.2, ihs h.2.2.2.2, fam]
  case nil => cases m <;> simp only [eraseWith]
  case cons iha iht =>
    rcases m with _ | (_ | ⟨k, ks⟩) | _ | _ | (_ | ⟨_ | _, _⟩) | _
    all_goals first
      | (cases k <;> simp only [eraseWith, iha h.1, iht h.2])
      | simp only [eraseWith, iha h.1, iht h.2]
  case branch iha iht => cases m <;> simp only [eraseWith, iha h.1, iht h.2]
  all_goals simp only [eraseWith]

namespace Stages

variable {K : Calculus} {B : Base} {r : Stages} {Γ : Ctx} {J : Form}

/-- a constant declared in a signature. -/
def Known (B : Base) (r : Stages) (g : Nat) : Prop :=
  ((load B r).sig.definitions g).isSome ∨ (opaques r g).isSome

/-- a run fact in the scope of a signature. -/
def InScope (K : Calculus) (r : Stages) (i : Nat) : Prop :=
  ∃ earlier b budget, K.scope r i earlier b budget

/-- the information about names which each judgement carries. -/
def Named (N I : Nat → Prop) : Form → Prop
  | .typed t _ => t.Uses N I
  | .fields s _ _ => s.IsSpine ∧ s.Uses N I
  | .fieldsEqual s s' _ _ => s.IsSpine ∧ s'.IsSpine
  | .equal _ _ _ => True

/-- **a typed term mentions only declared constants and run facts in scope.** -/
theorem Judge.named (d : Judge K B r Γ J) : Named (Known B r) (InScope K r) J := by
  induction d <;> simp only [Named, Tm.Uses, Tm.IsSpine] at *
  case const found _ _ _ _ _ _ => exact .inl (by rw [found]; rfl)
  case partialConst found => exact .inr (by rw [found]; rfl)
  case byRun scope _ _ _ _ _ _ => exact ⟨_, _, _, scope⟩
  case litCase branches _ _ _ _ p bs d s =>
    obtain ⟨n, hn⟩ := Tm.fresh _
    exact ⟨p, branches.uses bs, d n (hn n (Nat.le_refl _)), s⟩
  case call fits _ ih =>
    obtain ⟨name, arguments⟩ := Tm.Uses.apps_parts fits.isSpine ih
    exact ⟨name, fits.isSpine, arguments⟩
  all_goals grind

/-- typing scopes both single terms and argument lists. -/
theorem Judge.inScope (d : Judge K B r Γ J) : LambdaP.Full.InScope Γ J := by
  induction d <;> simp only [LambdaP.Full.InScope, Tm.Scoped, List.length_cons] at *
  case var v => exact v.bound
  case litCase branches _ _ _ _ p bs d s =>
    obtain ⟨n, hn⟩ := Tm.fresh _
    exact ⟨p, branches.scoped bs, d n (hn n (Nat.le_refl _)), s⟩
  case call fits _ ih => exact (apps_scoped fits.isSpine ih).2
  all_goals first | trivial | (repeat' first | assumption | constructor)

/-- a typed term is scoped. so a term checked in the empty context is closed, and the calculus
needs no separate condition on free variables. -/
theorem Judge.scoped {t A} (d : Judge K B r Γ (.typed t A)) : t.Scoped Γ.length := d.inScope

/-- a typed term uses declared names. -/
theorem Judge.uses {t A} (d : Judge K B r Γ (.typed t A)) :
    t.Uses (Known B r) (InScope K r) := d.named

/-- **every judgement of the pure target over the total tables is a judgement of the source.** -/
theorem _root_.LambdaP.Full.Judg.source {S : Signature} (d : Judg S Γ J)
    (same : S = (load B r).sig) : Judge K B r Γ J := by
  subst same
  induction d with
  | nil => exact .nil
  | cons _ _ a s => exact .cons a s
  | nilEq => exact .nilEq
  | consEq _ _ a s => exact .consEq a s
  | var v => exact .var v
  | sort => exact .sort
  | pi _ _ a b => exact .pi a b
  | lam _ _ _ a b c => exact .lam a b c
  | app _ _ f a => exact .app f a
  | letE _ _ _ a b c => exact .letE a b c
  | void => exact .void
  | abort _ _ a e => exact .abort a e
  | id _ _ _ a x y => exact .id a x y
  | refl _ _ a x => exact .refl a x
  | jElim _ _ _ _ _ _ a x y q p d => exact .jElim a x y q p d
  | litTy => exact .litTy
  | lit => exact .lit
  | prim o _ _ a t => exact .prim o a t
  | const g c b _ _ t d => exact .const g c b t d
  | data f m _ _ valid _ small _ _ p ix pars types uses =>
      exact .data f m p ix valid pars small types uses
  | con f m c _ _ _ p a t => exact .con f m c p a t
  | elim f m g _ _ _ _ _ p ms hs ix s => exact .elim f m g p ms hs ix s
  | split f m g _ _ _ _ _ p ms hs ix s => exact .split f m g p ms hs ix s
  | conv _ _ a b => exact .conv a b
  | reflexive _ a => exact .reflexive a
  | symm _ a => exact .symm a
  | trans _ _ a b => exact .trans a b
  | convEq _ _ a b => exact .convEq a b
  | piCong _ _ a b => exact .piCong a b
  | lamCong _ _ _ a b c => exact .lamCong a b c
  | appCong _ _ f a => exact .appCong f a
  | letCong _ _ _ a b c => exact .letCong a b c
  | abortCong _ _ a e => exact .abortCong a e
  | idCong _ _ _ a x y => exact .idCong a x y
  | reflCong _ _ a x => exact .reflCong a x
  | jCong _ _ _ _ _ _ a x y q p d => exact .jCong a x y q p d
  | primCong o _ _ a t => exact .primCong o a t
  | dataCong f m _ _ _ p ix t => exact .dataCong f m p ix t
  | conCong f m c _ _ _ p a t => exact .conCong f m c p a t
  | elimCong f m g _ _ _ _ _ p ms hs ix s => exact .elimCong f m g p ms hs ix s
  | splitCong f m g _ _ _ _ _ p ms hs ix s => exact .splitCong f m g p ms hs ix s
  | beta _ _ _ _ a b c d => exact .beta a b c d
  | zeta _ _ _ a b c => exact .zeta a b c
  | jRefl _ _ a b => exact .jRefl a b
  | splitElim _ _ a b => exact .splitElim a b
  | call o fits _ a => exact .call o fits a
  | callCong o fits fits' _ a => exact .callCong o fits fits' a
  | callApps o fits _ a => exact .callApps o fits a
  | litCaseBranch bs _ e _ a b => exact .litCaseBranch bs a e b
  | litCaseFallback bs _ e _ a b => exact .litCaseFallback bs a e b
  | primCompute o e c d s _ _ _ a t b => exact .primCompute o e c d s a t b
  | unfold g c b _ _ t d => exact .unfold g c b t d
  | iota f m c g p s _ _ a b => exact .iota f m c g p s a b
  | litCase bs _ _ _ _ p b d s => exact .litCase bs p b d s
  | litCaseCong bs bs' _ e _ _ _ p b d s => exact .litCaseCong bs bs' p e b d s

end Stages

end LambdaP.Full
