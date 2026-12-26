/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreeRead

/-!
# the primitive table condition for dependent telescopes
-/

namespace LambdaP.Full

/-- the first order checks in the preceding context of each argument. -/
def FirstArgs (U : Signature) (Γ : Ctx) (ts : List Tm) : Prop :=
  ∀ before A rest, ts = before ++ A :: rest →
    Formed U (before.reverse ++ Γ) ∧ FirstOrder U (before.reverse ++ Γ) A

variable {U S : Signature} {R : Runtime} {p : Primitive} {Γ : Ctx}
  {σ τ : Sub} {a b c : Tm} {ts : List Tm}

/-- reading the argument telescope and comparing it with every other
witnessed spelling of its runtime tree. -/
theorem TreeWorld.arguments (world : TreeWorld U S R)
    (first : FirstArgs U Γ ts) (types : Telescope S R Γ ts)
    (env : Env S R Γ σ τ) (sub : SubTyped U τ Γ [])
    (args : SpineAt S R (bound ts) σ a b c) :
    ∃ t u v w, Canonical U true t w ∧ Judg U [] (.fields t (bound ts) τ) ∧
      Red S .deep b u ∧ Red S .deep c v ∧ Canonical S true u w ∧ Canonical S true v w ∧
      ∀ {z r}, Canonical S true z w → Env S R Γ σ r → SpineAt S R (bound ts) r z z z →
        SpineAt S R (bound ts) σ a a z := by
  induction ts generalizing Γ σ τ a b c with
  | nil =>
    cases args
    refine ⟨_, _, _, _, .nil, .nil, .deepNil, .deepNil, .nil, .nil, ?_⟩
    intro _ _ _ _ z
    cases z
    exact .nil
  | cons A ts ih =>
    cases args with
    | @cons _ _ _ x y z s t u xy xz more =>
      obtain ⟨wf, fo⟩ := first [] _ _ rfl
      have focus : Focus U (A.subst τ) := ⟨Γ, A, τ, wf, sub, fo, rfl⟩
      obtain ⟨i, form, sem⟩ := types.head
      have change := sem env.left env
      obtain ⟨w, l, r, val, tree, ty, link, dl, dr, cl, cr, comp⟩ :=
        world.read focus ((xy.symm.trans xz).convert change)
      have first' : FirstArgs U (A :: Γ) ts := by
        intro before T rest e
        have next := first (A :: before) T rest (by rw [e]; rfl)
        rw [List.reverse_cons, List.append_assoc] at next
        exact next
      have step := env.push ⟨i, form⟩ change (xy.trans (link.convert change.symm))
      obtain ⟨ws, ls, rs, vals, trees, tys, dls, drs, cls, crs, comps⟩ :=
        ih first' types.tail step (sub.cons ty) more
      refine ⟨_, _, _, _, .cons tree trees, .cons ty tys, .deepCons dl dls,
        .deepCons dr drs, .cons cl cls, .cons cr crs, ?_⟩
      intro q σ' canon other rel
      cases canon with
      | cons head tail =>
        cases rel with
        | cons eq _ rest =>
          have move := sem other.left other
          have qrel := comp _ head ((eq.convert move.symm).convert change)
          have same := xy.trans (qrel.convert change.symm)
          exact .cons xy.left same (comps tail (other.push ⟨i, form⟩ move same) rest)

/-- the tree hypothesis reduces to reflection of closed index conversions. -/
theorem TreeWorld.trees (world : TreeWorld U S R) (check : p.Checked U) : p.Reads U S R := by
  intro a b c args
  have first : FirstArgs U [] p.args := by
    intro before A rest e
    rw [List.append_nil]
    exact ⟨check.formed before A rest e, (check.args before A rest e).2⟩
  obtain ⟨t, u, v, w, tree, ty, l, r, cu, cv, compare⟩ :=
    world.arguments first (check.telescope world.ext world.model) (.nil (τ := blank)) .empty args
  exact ⟨t, u, v, w, tree, ty, l, r, cu, cv,
    fun _ canon typed => compare (canon.extend world.ext) .nil (world.fields typed)⟩

/-- no member in the signature has indices. parameters and field types are
unrestricted apart from the checks of the signature. -/
def Unindexed (S : Signature) : Prop :=
  ∀ {f F}, S.families f = some F → ∀ M ∈ F.members, M.indices = []

/-- in the absence of indices both tuples are empty. -/
theorem Unindexed.reflects (h : Unindexed S) (ext : Extends U S) : ReflectsIndices U S := by
  intro f F j M p ix iy found mem _ left right _
  rw [h (ext.families found) M (List.mem_of_getElem? mem)] at left right ⊢
  rw [left.fields_nil, right.fields_nil]
  exact .nilEq

/-- the fundamental lemma with only closed index reflection left to prove. -/
theorem Ordered.modelOfReflection (sig : Ordered S)
    (reflects : ∀ {U}, Ordered U → Extends U S → ReflectsIndices U S) (R : Runtime) :
    Interprets S S R := by
  apply sig.interprets
  intro U o p prev ext model _ check
  exact TreeWorld.trees ⟨prev, sig, ext, model, ReflectsIndices.agreement (reflects prev ext) R⟩ check

/-- **the fundamental lemma for unindexed families**, including dependent
parameters, nested data, functional recursive fields and primitive tables. -/
theorem Ordered.unindexedModel (sig : Ordered S) (h : Unindexed S) (R : Runtime) :
    Interprets S S R :=
  sig.modelOfReflection (fun _ ext => h.reflects ext) R

/-- consistency, disjointness and canonicity for unindexed families. -/
theorem Ordered.unindexedKernel (sig : Ordered S) (h : Unindexed S) (R : Runtime) :
    PureKernel S :=
  Interprets.pureKernel (sig.unindexedModel h R)

end LambdaP.Full
