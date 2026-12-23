/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.JElim

/-!
# interpretation of literal cases
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {Γ : Ctx} {P P' bs bs' d d' s s' : Tm} {i n : Nat}

/-- conversion of a case after reducing only its scrutinee. -/
theorem case_equal (sig : CheckedTables S) (labels : bs.IsBranches)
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
  have ty := (change.ends sig .nil).2.1
  apply Judg.trans change
  have eq := Judg.appCong (B := .sort i) (.reflexive m) e
  unfold Tm.atLiteral
  cases found : bs.find n with
  | none => exact .litCaseFallback labels ty found (.conv (fallback _ found) (.symm eq))
  | some b => exact .litCaseBranch labels ty found (.conv (branches _ _ found) (.symm eq))

/-- both endpoints of a related pair are blocked, or one literal is read for both. -/
theorem Related.literal (h : Related S .litTy s s') : (Blocked S s ∧ Blocked S s') ∨
    ∃ n, Related S .litTy s (.lit n) ∧ Steps S s (.lit n) ∧ Steps S s' (.lit n) := by
  rcases (h.atMeaning (lit_meaning _)).2.2.2 with h | ⟨v, a, b⟩
  · exact .inl h
  exact .inr ⟨v, ⟨_, _, lit_meaning _, h.checked.left, .lit, a.2.2,
    .inr ⟨v, a, .refl .lit⟩⟩, a.1, b.1⟩

/-- related branches at every literal suffice for both case rules. -/
theorem Linked.litCase (sig : CheckedTables S) (labels : bs.IsBranches) (labels' : bs'.IsBranches)
    (eq : Judg S Γ (.equal (.litCase P bs d s) (.litCase P' bs' d' s') (.app true P s)))
    (m : Linked S Γ (.pi true .litTy (.sort i)) P P)
    (branches : ∀ v, Linked S Γ (.app true P (.lit v)) (bs.atLiteral d v) (bs'.atLiteral d' v))
    (scr : Linked S Γ .litTy s s') :
    Linked S Γ (.app true P s) (.litCase P bs d s) (.litCase P' bs' d' s') := by
  intro ρ σ τ l r
  rcases (scr l r).literal with ⟨bl, br⟩ | ⟨n, h, ls, rs⟩
  · have here := scr.left l.left l.left
    obtain ⟨_, res, _⟩ := ((m l.left l.left).app here here).decode
    exact (eq.closings sig l r).blocked res (bl.litCase _ _ _) (br.litCase _ _ _)
  have arg := (scr.left l.left l).trans h
  have motive := m l.left l.left
  have result : Related S (.sort i) (.app true (P.subst ρ) (.lit n)) ((Tm.app true P s).subst ρ) :=
    (motive.app arg.left arg).symm
  have atBase : ∀ v, Typed S ((bs.subst ρ).atLiteral (d.subst ρ) v)
      (.app true (P.subst ρ) (.lit v)) := by
    intro v
    rw [Tm.atLiteral_subst labels]
    exact (branches v l.left r).checked.left
  have e := case_equal (i := i) (d := d.subst ρ) sig (labels.subst ρ) motive.checked.left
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
      Linked S Γ (.app true P (.lit v)) a b)
    (fallback : ∀ v, bs.find v = none → Linked S Γ (.app true P (.lit v)) d d')
    (v : Nat) :
    Linked S Γ (.app true P (.lit v)) (bs.atLiteral d v) (bs'.atLiteral d' v) := by
  have h := same v
  unfold Tm.atLiteral
  cases a : bs.find v <;> cases b : bs'.find v <;> rw [a, b] at h
  · exact fun {_ _ _} l r => fallback v a l r
  · cases h
  · cases h
  · exact fun {_ _ _} l r => branches v _ _ a b l r

end LambdaP.Full.Open
