/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Identity

/-!
# interpretation of identity elimination
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {Γ : Ctx} {i j : Nat}
  {A x P d y q A' x' P' d' y' q' : Tm}

/-- the proof argument is the only position inspected by a head step. -/
theorem Steps.jHead {C t} (h : Steps S q (.refl C t)) :
    Steps S (.jElim A x P d y q) d := by
  suffices ∀ u, Steps S q u → Steps S (.jElim A x P d y q) (.jElim A x P d y u) from
    (this _ h).trans (.step .jRefl (.refl _))
  clear h
  intro u r
  induction r with
  | refl => exact .refl _
  | step a _ ih => exact .step (.jProof a) ih

/-- both applications of the motive respect the endpoint and proof witnesses. -/
theorem Related.motiveJ
    (m : Related S R (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) P P)
    (a : Related S R A x y) (p : Related S R (.id A x y) q (.refl A x)) :
    Related S R (.sort j) (.app true (.app true P y) q)
      (.app true (.app true P x) (.refl A x)) := by
  have first := m.app a.right a.symm
  rw [j_domain] at first
  exact first.app p.left p

/-- at a witnessed proof the eliminator converts to its base case. -/
theorem Related.jEquation (sig : Ordered S) (ty : Typed S A (.sort i))
    (m : Related S R (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) P P)
    (a : Related S R A x y) (p : Related S R (.id A x y) q (.refl A x))
    (base : Typed S d (.app true (.app true P x) (.refl A x))) :
    Equal S (.jElim A x P d y q) d (.app true (.app true P y) q) := by
  have e := Judg.jCong (j := j) (.reflexive ty) (.reflexive a.checked.left)
    (.reflexive a.checked.right) p.checked.equal m.checked.equal (.reflexive base)
  have change := m.checked.equal.j_apps (.reflexive a.checked.right) p.checked.equal
  have right := (e.endpoints sig .nil).2.1
  have body := Judg.conv base (.symm (m.motiveJ a p).checked.equal)
  exact .trans e (.convEq (.jRefl (.conv right change) (.conv body change)) (.symm change))

/-- lift a computation at the common substitution to two different endpoints. -/
theorem Linked.reduce {B t u v w : Tm} {ρ σ τ : Sub} (sig : Ordered S)
    (eq : Judg S Γ (.equal t u B)) (l : Env S R Γ ρ σ) (r : Env S R Γ ρ τ)
    (base : Equal S (t.subst ρ) w (B.subst ρ))
    (body : Related S R (B.subst ρ) (v.subst σ) (d.subst τ))
    (left : Equal S w (v.subst σ) (B.subst ρ))
    (s : Steps S (t.subst σ) (v.subst σ)) (s' : Steps S (u.subst τ) (d.subst τ)) :
    Related S R (B.subst ρ) (t.subst σ) (u.subst τ) := by
  have e := (eq.instances sig l r).equal
  have h := (eq.instances sig l.left r).equal
  exact body.contracts (eq.instances sig l r)
    (.trans e (.trans (.symm h) (.trans base left))) s s'

/-- identity elimination and its congruence, with the result at the base motive. -/
theorem Linked.jElim (sig : Ordered S)
    (eq : Judg S Γ (.equal (.jElim A x P d y q) (.jElim A' x' P' d' y' q')
      (.app true (.app true P y) q)))
    (ty : Linked S R Γ (.sort i) A A)
    (proof : Linked S R Γ (.id A x y) q q')
    (m : Linked S R Γ (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j))) P P)
    (base : Linked S R Γ (.app true (.app true P x) (.refl A x)) d d') :
    Linked S R Γ (.app true (.app true P y) q) (.jElim A x P d y q)
      (.jElim A' x' P' d' y' q') := by
  intro ρ σ τ l r
  obtain ⟨a, p, _, _⟩ := (proof.left l.left l.left).proof sig
  obtain ⟨_, _, ⟨_, _, s⟩, _, _, s'⟩ := (proof l r).proof sig
  have motive := m l.left l.left
  simp only [Tm.subst, Tm.shift_subst_up] at motive
  have res := (motive.motiveJ a p).symm
  exact Linked.reduce (v := d) (d := d') sig eq l r
    (Related.jEquation sig (ty l.left l.left).checked.left motive a p
      (base l.left r).checked.left)
    ((base l r).convert res) ((base.left l.left l |>.convert res).checked.equal) s.jHead s'.jHead

end LambdaP.Full
