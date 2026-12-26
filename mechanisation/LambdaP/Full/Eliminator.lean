/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Selection

/-!
# closing the eliminator and its motive
-/

namespace LambdaP.Full

/-- the result of applying the selected motive. -/
def resultAt (ms : Tm) (j : Nat) (ix s : Tm) : Tm :=
  .app true (apps ((ms.get j).getD .nil) [] ix) s

/-- the fixed arguments in a comparison of two eliminations. -/
structure CasesAt (S : Signature) (R : Runtime) (f : Nat) (F : Family) (l : Nat)
    (p ms hs q mt ht : Tm) : Prop where
  params : SpineAt S R (bound F.params) blank p p q
  motives : SpineAt S R (motiveTele f F l 0 F.members) (p.spineSub blank) ms ms mt
  methods : SpineAt S R (methodTele f F) (ms.spineSub (p.spineSub blank)) hs hs ht

/-- the semantic test for all the eliminators of a closed family. -/
def Eliminates (S : Signature) (R : Runtime) (f : Nat) (F : Family) : Prop :=
  ∀ {j M l p ms hs q mt ht ix iy s t}, F.members[j]? = some M →
    CasesAt S R f F l p ms hs q mt ht →
    SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy →
    Related S R (.data f j p ix) s t →
    Related S R (resultAt ms j ix s) (.elim f j p ms hs ix s) (.elim f j q mt ht iy t)

variable {S : Signature} {R : Runtime} {F : Family} {f j l : Nat} {M : Member}
  {p ms hs q mt ht ix iy s t m : Tm} {Γ : Ctx}

/-- related instances of a motive respect its index arguments. -/
theorem Related.indices {ts : List Tm} {σ a b u}
    (fn : Related S R ((pis (ts.map fun A => (true, A)) u).subst σ) a b)
    (args : SpineAt S R (bound ts) σ ix ix iy) :
    Related S R (u.subst (ix.spineSub σ)) (LambdaP.Full.apps a [] ix) (LambdaP.Full.apps b [] iy) := by
  induction ts generalizing σ ix iy a b with
  | nil => cases args; exact fn
  | cons A ts ih =>
    cases args with
    | cons x y tail =>
      have h := Related.app (k := true) (A := A.subst σ)
        (B := (pis (ts.map fun T => (true, T)) u).subst σ.up) fn x y
      rw [Tm.subst_up_inst] at h
      have out := ih h tail
      exact out

/-- the motive gives a related result type for each related pair of majors. -/
theorem CasesAt.result (h : CasesAt S R f F l p ms hs q mt ht) (mem : F.members[j]? = some M)
    (inds : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy)
    (major : Related S R (.data f j p ix) s t) :
    Related S R (.sort l) (resultAt ms j ix s) (resultAt mt j iy t) := by
  obtain ⟨a, b, get, get', motive⟩ := h.motives.motive mem
  unfold motiveType at motive
  have fn := motive.indices inds
  rw [motive_major h.params.first.1 inds.first.1] at fn
  unfold resultAt
  rw [get, get']
  exact fn.app major.left major

/-- all fixed arguments relate to themselves. -/
theorem CasesAt.self (h : CasesAt S R f F l p ms hs q mt ht) :
    CasesAt S R f F l p ms hs p ms hs :=
  ⟨h.params.self, h.motives.self, h.methods.self⟩

/-- the syntactic comparison used at every recursive call. -/
theorem CasesAt.equal (h : CasesAt S R f F l p ms hs q mt ht) (found : S.families f = some F)
    (mem : F.members[j]? = some M) (inds : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy)
    (major : Equal S s t (.data f j p ix)) :
    Equal S (.elim f j p ms hs ix s) (.elim f j q mt ht iy t) (resultAt ms j ix s) := by
  obtain ⟨a, _, get, _⟩ := h.motives.motive mem
  unfold resultAt
  rw [get]
  exact .elimCong found mem get h.params.second h.motives.second h.methods.second inds.second major

/-- generation of the three spines needed for closing an eliminator. -/
theorem Judg.elimShape {A} (h : Judg S Γ (.typed (.elim f j p ms hs ix s) A)) :
    p.IsSpine ∧ ms.IsSpine ∧ ix.IsSpine := by
  generalize shape : Form.typed (.elim f j p ms hs ix s) A = J at h
  induction h generalizing A <;> cases shape
  case elim => refine ⟨?_, ?_, ?_⟩ <;> solve_by_elim [Judg.isSpine]
  case conv => solve_by_elim

/-- interpretation of closed elimination gives the open operation by
comparison through the common substitution. -/
theorem Presentation.model (d : Presentation S R f F) (sig : Ordered S)
    (fold : Eliminates S R f F) : Family.Model S R f F where
  form := fun mem eq pars inds => d.form sig mem eq pars inds
  node := fun mem ctor eq pars args => d.node sig mem ctor eq pars args
  eliminate := by
    intro Γ j M p q ms mt hs ht ix iy s t l m mem get eq pars motives methods inds major ρ σ τ a b
    obtain ⟨ps, msp, shape⟩ := (eq.endpoints sig a.formed).1.elimShape
    have params := pars a b
    have ms' := motives.atParams ps a b
    have hs' := methods.atMotives ps msp a b
    have ix' := inds.atParams ps a b
    have left : CasesAt S R f F l _ _ _ _ _ _ :=
      ⟨params.swap.base, ms'.swap.base, hs'.swap.base⟩
    have right : CasesAt S R f F l _ _ _ _ _ _ := ⟨params.base, ms'.base, hs'.base⟩
    have first := fold mem left ix'.swap.base (major.left a.left a)
    have other := fold mem right ix'.base (major a.left b)
    have out := first.symm.trans other
    unfold resultAt at out
    rw [get_subst ρ ms j m get] at out
    simp only [Tm.subst, apps_subst ρ ix shape]
    exact out

end LambdaP.Full
