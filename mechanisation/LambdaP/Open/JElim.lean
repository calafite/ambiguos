/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Identity

/-!
# interpretation of identity elimination
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {Γ : Ctx} {i j : Nat}
  {A x P d y q A' x' P' d' y' q' : Tm}

/-- both applications of the motive respect the endpoint and proof witnesses. -/
theorem Related.motiveJ
    (m : Related S (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) P P)
    (a : Related S A x y) (p : Related S (.id A x y) q (.refl A x)) :
    Related S (.sort j) (.app true (.app true P y) q)
      (.app true (.app true P x) (.refl A x)) := by
  have first := m.app a.right a.symm
  rw [j_domain] at first
  exact first.app p.left p

/-- at a witnessed proof the eliminator converts to its base case. -/
theorem Related.jEquation (sig : CheckedTables S) (ty : Typed S A (.sort i))
    (m : Related S (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) P P)
    (a : Related S A x y) (p : Related S (.id A x y) q (.refl A x))
    (base : Typed S d (.app true (.app true P x) (.refl A x))) :
    Equal S (.jElim A x P d y q) d (.app true (.app true P y) q) := by
  have e := Judg.jCong (j := j) (.reflexive ty) (.reflexive a.checked.left)
    (.reflexive a.checked.right) p.checked.equal m.checked.equal (.reflexive base)
  have change := m.checked.equal.j_apps (.reflexive a.checked.right) p.checked.equal
  have right := (e.ends sig .nil).2.1
  have body := Judg.conv base (.symm (m.motiveJ a p).checked.equal)
  exact .trans e (.convEq (.jRefl (.conv right change) (.conv body change)) (.symm change))

/-- lift a computation at the common substitution to two different endpoints. -/
theorem Linked.reduce {B t u v w : Tm} {ρ σ τ : Sub} (sig : CheckedTables S)
    (eq : Judg S Γ (.equal t u B)) (l : Env S Γ ρ σ) (r : Env S Γ ρ τ)
    (base : Equal S (t.subst ρ) w (B.subst ρ))
    (body : Related S (B.subst ρ) (v.subst σ) (d.subst τ))
    (left : Equal S w (v.subst σ) (B.subst ρ))
    (s : Steps S (t.subst σ) (v.subst σ)) (s' : Steps S (u.subst τ) (d.subst τ)) :
    Related S (B.subst ρ) (t.subst σ) (u.subst τ) := by
  have e := (eq.closings sig l r).equal
  have h := (eq.closings sig l.left r).equal
  exact body.contracts (eq.closings sig l r)
    (.trans e (.trans (.symm h) (.trans base left))) s s'

/-- identity elimination and its congruence, with the result at the base motive. -/
theorem Linked.jElim (sig : CheckedTables S)
    (eq : Judg S Γ (.equal (.jElim A x P d y q) (.jElim A' x' P' d' y' q')
      (.app true (.app true P y) q)))
    (ty : Linked S Γ (.sort i) A A)
    (right : Linked S Γ A y y) (proof : Linked S Γ (.id A x y) q q')
    (m : Linked S Γ (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) P P)
    (base : Linked S Γ (.app true (.app true P x) (.refl A x)) d d') :
    Linked S Γ (.app true (.app true P y) q) (.jElim A x P d y q)
      (.jElim A' x' P' d' y' q') := by
  intro ρ σ τ l r
  have motive := m l.left l.left
  simp only [Tm.subst, Tm.shift_subst_up] at motive
  rcases (proof l r).proof sig with ⟨bq, bq'⟩ | ⟨_, _, ⟨_, _, s⟩, _, _, s'⟩
  · have b := right l.left l.left
    have first : Related S ((Tm.pi true (.id (A.subst ρ).shift (x.subst ρ).shift (.var 0))
        (.sort j)).inst (y.subst ρ)) _ _ := motive.app b b
    rw [j_domain] at first
    have q := proof.left l.left l.left
    obtain ⟨_, res, _⟩ := (first.app q q).decode
    exact (eq.closings sig l r).blocked res (bq.jElim _ _ _ _ _) (bq'.jElim _ _ _ _ _)
  rcases (proof.left l.left l).proof sig with ⟨_, stop⟩ | ⟨a, p, _, _⟩
  · exact (stop.no_value s trivial).elim
  have res := (motive.motiveJ a p).symm
  exact Linked.reduce (v := d) (d := d') sig eq l r
    (Related.jEquation sig (ty l.left l.left).checked.left motive a p
      (base l.left r).checked.left)
    ((base l r).convert res) ((base.left l.left l |>.convert res).checked.equal) s.jHead s'.jHead

end LambdaP.Full.Open
