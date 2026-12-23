/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Node

/-!
# selecting a method and its motive
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {F : Family} {f j c l : Nat} {M : Member} {C : Ctor}
  {p ms ms' hs hs' : Tm} {σ : Sub}

/-- pointwise method selection. earlier methods do not extend the base. -/
theorem SpineAt.method (h : SpineAt S (methodTele f F) σ hs hs hs')
    (member : F.members[j]? = some M) (ctor : M.ctors[c]? = some C) :
    ∃ t u, hs.get (F.methodIndex j c) = some t ∧ hs'.get (F.methodIndex j c) = some u ∧
      Related S ((methodType f F j c C).subst σ) t u := by
  suffices ∀ (cs : List (Nat × Nat × Ctor)) (i : Nat) (s s' : Tm),
      cs[i]? = some (j, c, C) →
      SpineAt S (cs.map fun (m, k, D) => ⟨true, methodType f F m k D, false⟩) σ s s s' →
      ∃ t u, s.get i = some t ∧ s'.get i = some u ∧
        Related S ((methodType f F j c C).subst σ) t u from
    this _ _ _ _ (Family.methodAt member ctor) h
  intro cs
  induction cs with
  | nil => intro _ _ _ e; cases e
  | cons x xs ih =>
    intro i s s' e sp
    cases sp with
    | cons _ pair rest =>
      cases i with
      | zero => cases e; exact ⟨_, _, rfl, rfl, pair⟩
      | succ i => exact ih i _ _ e rest

/-- a selected motive has the semantic type computed in the parameter context. -/
theorem SpineAt.motive (h : SpineAt S (motiveTele f F l 0 F.members) σ ms ms ms')
    (member : F.members[j]? = some M) :
    ∃ t u, ms.get j = some t ∧ ms'.get j = some u ∧
      Related S ((motiveType f F j M l).subst σ) t u := by
  suffices ∀ (members : List Member) (k : Nat) (b : Sub) (s s' : Tm) (i : Nat),
      (∀ n, b (n + k) = σ n) →
      SpineAt S (motiveTele f F l k members) b s s s' →
      members[i]? = some M →
      ∃ t u, s.get i = some t ∧ s'.get i = some u ∧
        Related S ((motiveType f F (k + i) M l).subst σ) t u by
    simpa using this _ 0 σ _ _ _ (fun _ => rfl) h member
  intro members
  induction members with
  | nil => intro _ _ _ _ _ _ _ e; cases e
  | cons N ns ih =>
    intro k b s s' i base spine mem
    cases spine with
    | cons _ pair rest =>
      cases i with
      | zero =>
        cases mem
        refine ⟨_, _, rfl, rfl, ?_⟩
        simp only [Tm.subst_rename, funext base] at pair
        exact pair
      | succ i =>
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih _ _ _ _ i (fun n => base n) rest mem

/-- parameter and motive spines together give the base of the method types. -/
theorem LinkedFields.atMotives {Γ es ρ τ a b}
    (h : LinkedFields S Γ es (ms.spineSub (p.spineSub blank)) a b)
    (ps : p.IsSpine) (m : ms.IsSpine) (l : Env S Γ ρ σ) (r : Env S Γ ρ τ) :
    SpineAt S es ((ms.subst ρ).spineSub ((p.subst ρ).spineSub blank))
      (a.subst ρ) (a.subst σ) (b.subst τ) := by
  have out := h l r
  rw [spineSub_subst' ρ ms m, spineSub_subst' ρ p ps] at out
  exact out

end LambdaP.Full.Open
