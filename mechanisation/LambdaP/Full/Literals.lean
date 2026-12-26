/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.JElim

/-!
# interpretation of literal cases
-/

namespace LambdaP.Full

/-- select an explicit branch or the default. -/
def Tm.atLiteral (bs d : Tm) (n : Nat) : Tm := (bs.find n).getD d

variable {S : Signature} {R : Runtime} {Γ : Ctx} {P P' bs bs' d d' s s' : Tm} {i n : Nat}

/-- substitution commutes with branch selection. -/
theorem Tm.atLiteral_subst (h : bs.IsBranches) (d : Tm) (n : Nat) (σ : Sub) :
    (bs.subst σ).atLiteral (d.subst σ) n = (bs.atLiteral d n).subst σ := by
  unfold Tm.atLiteral
  rw [find_subst σ bs h]
  cases bs.find n <;> rfl

/-- head evaluation follows a literal scrutinee and selects its branch. -/
theorem Steps.literal (h : Steps S s (.lit n)) :
    Steps S (.litCase P bs d s) (bs.atLiteral d n) := by
  have lift : ∀ t u, Steps S t u → Steps S (.litCase P bs d t) (.litCase P bs d u) := by
    intro t u r
    induction r with
    | refl => exact .refl _
    | step a _ ih => exact .step (.litScrutinee a) ih
  apply (lift _ _ h).trans
  unfold Tm.atLiteral
  cases e : bs.find n with
  | some b => exact .step (.litBranch e) (.refl _)
  | none => exact .step (.litFallback e) (.refl _)

/-- conversion of a case after reducing only its scrutinee. -/
theorem Judg.literalEq (sig : Ordered S) (labels : bs.IsBranches)
    (m : Typed S P (.pi true .litTy (.sort i)))
    (branches : ∀ v body, bs.find v = some body → Typed S body (.app true P (.lit v)))
    (fallback : ∀ v, bs.find v = none → Typed S d (.app true P (.lit v)))
    (e : Equal S s (.lit n) .litTy) :
    Equal S (.litCase P bs d s) (bs.atLiteral d n) (.app true P s) := by
  have same : ∀ v a b, bs.find v = some a → bs.find v = some b →
      Equal S a b (.app true P (.lit v)) := by
    intro v a b ea eb
    rw [ea] at eb
    cases eb
    exact .reflexive (branches _ _ ea)
  have change := Judg.litCaseCong labels labels (.reflexive m) (fun _ => rfl) same
    (fun v h => .reflexive (fallback v h)) e
  have ty := (change.endpoints sig .nil).2.1
  apply Judg.trans change
  have eq := Judg.appCong (B := .sort i) (.reflexive m) e
  unfold Tm.atLiteral
  cases found : bs.find n with
  | none => exact .litCaseFallback labels ty found (.conv (fallback _ found) (.symm eq))
  | some b => exact .litCaseBranch labels ty found (.conv (branches _ _ found) (.symm eq))

/-- read one literal for both endpoints of a related pair. -/
theorem Related.literal (h : Related S R .litTy s s') :
    ∃ n, Related S R .litTy s (.lit n) ∧ Steps S s (.lit n) ∧ Steps S s' (.lit n) := by
  obtain ⟨v, a, b⟩ := (h.atMeaning (lit_meaning _ _)).2.2.2
  exact ⟨v, ⟨_, _, lit_meaning _ _, h.checked.left, .lit, a.2.2,
    ⟨v, a, .refl .lit⟩⟩, a.1, b.1⟩

/-- related branches at every literal suffice for both case rules. -/
theorem Linked.litCase (sig : Ordered S) (labels : bs.IsBranches) (labels' : bs'.IsBranches)
    (eq : Judg S Γ (.equal (.litCase P bs d s) (.litCase P' bs' d' s') (.app true P s)))
    (m : Linked S R Γ (.pi true .litTy (.sort i)) P P)
    (branches : ∀ v, Linked S R Γ (.app true P (.lit v)) (bs.atLiteral d v) (bs'.atLiteral d' v))
    (scr : Linked S R Γ .litTy s s') :
    Linked S R Γ (.app true P s) (.litCase P bs d s) (.litCase P' bs' d' s') := by
  intro ρ σ τ l r
  obtain ⟨n, h, ls, rs⟩ := (scr l r).literal
  have arg := (scr.left l.left l).trans h
  have motive := m l.left l.left
  have result : Related S R (.sort i) (.app true (P.subst ρ) (.lit n)) ((Tm.app true P s).subst ρ) :=
    (motive.app arg.left arg).symm
  have atBase : ∀ v, Typed S ((bs.subst ρ).atLiteral (d.subst ρ) v)
      (.app true (P.subst ρ) (.lit v)) := by
    intro v
    rw [Tm.atLiteral_subst labels]
    exact (branches v l.left r).checked.left
  have e := Judg.literalEq (i := i) (d := d.subst ρ) sig (labels.subst ρ) motive.checked.left
    (fun v b found => by simpa [Tm.atLiteral, found] using atBase v)
    (fun v found => by simpa [Tm.atLiteral, found] using atBase v) arg.checked.equal
  rw [Tm.atLiteral_subst labels] at e
  refine Linked.reduce (v := bs.atLiteral d n) (d := bs'.atLiteral d' n) sig eq l r e
    ((branches n l r).convert result) ((Linked.left (branches n) l.left l).convert result).checked.equal ?_ ?_
  · rw [← Tm.atLiteral_subst labels]; exact ls.literal
  · rw [← Tm.atLiteral_subst labels']; exact rs.literal

/-- equal sets of explicit labels give related selections at every literal. -/
theorem Linked.selection
    (same : ∀ v, (bs.find v).isSome = (bs'.find v).isSome)
    (branches : ∀ v a b, bs.find v = some a → bs'.find v = some b →
      Linked S R Γ (.app true P (.lit v)) a b)
    (fallback : ∀ v, bs.find v = none → Linked S R Γ (.app true P (.lit v)) d d')
    (v : Nat) :
    Linked S R Γ (.app true P (.lit v)) (bs.atLiteral d v) (bs'.atLiteral d' v) := by
  have h := same v
  unfold Tm.atLiteral
  cases a : bs.find v <;> cases b : bs'.find v <;> rw [a, b] at h
  · exact fun {_ _ _} l r => fallback v a l r
  · cases h
  · cases h
  · exact fun {_ _ _} l r => branches v _ _ a b l r

end LambdaP.Full
