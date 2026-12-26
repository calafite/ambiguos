/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.FamilyConversion

/-!
# conversion of dependent eliminators and local definitions
-/

namespace LambdaP.Full

variable {S : Signature} {Γ : Ctx}

/-- closed typing holds in any context. -/
theorem Judg.inContext {t A} (h : Judg S [] (.typed t A)) : Judg S Γ (.typed t A) := by
  have d := h.subst (SubTyped.empty (σ := .var) (Γ := Γ))
  simpa only [Form.subst, Tm.subst_var] using d

/-- lookup in a formed context always gives a type. -/
theorem Formed.lookup {n A} (h : Formed S Γ) (v : Lookup Γ n A) : IsType S Γ A := by
  induction v with
  | here =>
      cases h with
      | cons _ d => exact ⟨_, d.weaken _⟩
  | there _ ih =>
      cases h with
      | cons rest _ =>
          obtain ⟨_, d⟩ := ih rest
          exact ⟨_, d.weaken _⟩

/-- after one application the second domain of the identity motive
is the identity type at the argument. -/
theorem j_domain (A x y : Tm) (j : Nat) :
    (Tm.pi true (.id A.shift x.shift (.var 0)) (.sort j)).inst y =
      .pi true (.id A x y) (.sort j) := by
  simp only [Tm.inst, Tm.subst, Tm.shift_inst, Sub.cons]

/-- the first application of the identity motive. -/
theorem Judg.j_first {A x P y j}
    (m : Judg S Γ (.typed P (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))))
    (d : Judg S Γ (.typed y A)) :
    Judg S Γ (.typed (.app true P y) (.pi true (.id A x y) (.sort j))) := by
  have h := Judg.app m d
  rwa [j_domain] at h

/-- congruence of both applications of the identity motive. -/
theorem Judg.j_apps {A x P P' y y' q q' j}
    (m : Judg S Γ (.equal P P' (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))))
    (e : Judg S Γ (.equal y y' A)) (proof : Judg S Γ (.equal q q' (.id A x y))) :
    Judg S Γ (.equal (.app true (.app true P y) q) (.app true (.app true P' y') q')
      (.sort j)) := by
  have h := Judg.appCong m e
  rw [j_domain] at h
  exact .appCong (B := .sort j) h proof

/-- conversion of the right identity eliminator changes its motive,
the reflexivity case and the result type together. -/
theorem Judg.j_right {A A' x x' P P' d' y y' q q' i j}
    (eA : Judg S Γ (.equal A A' (.sort i))) (ex : Judg S Γ (.equal x x' A))
    (ey : Judg S Γ (.equal y y' A)) (eq : Judg S Γ (.equal q q' (.id A x y)))
    (eP : Judg S Γ (.equal P P' (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))))
    (ty : Judg S Γ (.typed A' (.sort i))) (dx : Judg S Γ (.typed x' A))
    (dy : Judg S Γ (.typed y' A)) (dq : Judg S Γ (.typed q' (.id A x y)))
    (dm : Judg S Γ (.typed P' (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))))
    (dd : Judg S Γ (.typed d' (.app true (.app true P x) (.refl A x)))) :
    Judg S Γ (.typed (.jElim A' x' P' d' y' q') (.app true (.app true P y) q)) := by
  have shift : RenTyped Nat.succ Γ (A :: Γ) := fun _ _ v => .there v
  have idEq : Judg S (A :: Γ) (.equal (.id A.shift x.shift (.var 0))
      (.id A'.shift x'.shift (.var 0)) (.sort i)) :=
    .idCong (eA.rename shift) (ex.rename shift) (.reflexive (.var .here))
  refine .conv (.jElim (j := j) ty (.conv dx eA) (.conv dy eA) (.conv dq (.idCong eA ex ey))
    ?_ (.conv dd (eP.j_apps ex (.reflCong eA ex)))) (.symm (eP.j_apps ey eq))
  exact .conv dm (.piCong eA (.piCong idEq (.reflexive .sort)))

/-- the literal branches can be read back on either side, since explicit
labels coincide and the default is checked at every missing label. -/
theorem Judg.literal_sides {P P' bs bs' d d' s s' i}
    (left : bs.IsBranches) (right : bs'.IsBranches)
    (eP : Judg S Γ (.equal P P' (.pi true .litTy (.sort i))))
    (same : ∀ v, (bs.find v).isSome = (bs'.find v).isSome)
    (branches : ∀ v a b, bs.find v = some a → bs'.find v = some b →
      Judg S Γ (.typed a (.app true P (.lit v))) ∧ Judg S Γ (.typed b (.app true P (.lit v))))
    (fallback : ∀ v, bs.find v = none →
      Judg S Γ (.typed d (.app true P (.lit v))) ∧ Judg S Γ (.typed d' (.app true P (.lit v))))
    (es : Judg S Γ (.equal s s' .litTy))
    (mp : Judg S Γ (.typed P (.pi true .litTy (.sort i))))
    (mp' : Judg S Γ (.typed P' (.pi true .litTy (.sort i))))
    (ds : Judg S Γ (.typed s .litTy)) (ds' : Judg S Γ (.typed s' .litTy)) :
    Judg S Γ (.typed (.litCase P bs d s) (.app true P s)) ∧
      Judg S Γ (.typed (.litCase P' bs' d' s') (.app true P s)) := by
  refine ⟨.litCase left mp ?_ (fun v e => (fallback v e).1) ds,
    .conv (.litCase right mp' ?_ ?_ ds') (.symm (.appCong (B := .sort i) eP es))⟩
  · intro v a e
    cases e' : bs'.find v with
    | none => have := same v; rw [e, e'] at this; cases this
    | some b => exact (branches v a b e e').1
  · intro v b e
    cases e' : bs.find v with
    | none => have := same v; rw [e, e'] at this; cases this
    | some a =>
        exact .conv (branches v a b e' e).2
          (.appCong (B := .sort i) eP (.reflexive .lit))
  · intro v e
    have missing : bs.find v = none := by
      have h := same v
      rw [e] at h
      cases e' : bs.find v with
      | none => rfl
      | some => rw [e'] at h; cases h
    exact .conv (fallback v missing).2 (.appCong (B := .sort i) eP (.reflexive .lit))

end LambdaP.Full
