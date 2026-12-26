/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Node

/-!
# selecting a method and its motive
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j c l : Nat} {M : Member} {C : Ctor}
  {p ms ms' hs hs' : Tm} {σ : Sub}

/-- the position used by reduction is the position in the flattened declaration. -/
theorem Family.methodAt (member : F.members[j]? = some M) (ctor : M.ctors[c]? = some C) :
    F.constructors[F.methodIndex j c]? = some (j, c, C) := by
  suffices ∀ (blocks : List Member) (k j : Nat), blocks[j]? = some M →
      ((blocks.zipIdx k).map fun (N, n) =>
        N.ctors.zipIdx.map fun (D, i) => (n, i, D)).flatten[
          ((blocks.take j).map fun N => N.ctors.length).sum + c]? = some (k + j, c, C) by
    simpa [Family.constructors, Family.methodIndex] using this F.members 0 j member
  intro blocks
  induction blocks with
  | nil => intro _ _ h; cases h
  | cons N ns ih =>
    intro k i h
    cases i with
    | zero =>
      cases h
      have bound := (List.getElem?_eq_some_iff.mp ctor).choose
      simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.take_zero,
        List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]
      rw [List.getElem?_append_left (by simpa using bound), List.getElem?_map,
        List.getElem?_zipIdx, ctor]
      simp
    | succ i =>
      simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.take_succ_cons,
        List.sum_cons]
      rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_zipIdx,
        Nat.add_assoc, Nat.add_sub_cancel_left, show k + (i + 1) = k + 1 + i by omega]
      exact ih (k + 1) i h

/-- pointwise method selection. earlier methods do not extend the base. -/
theorem SpineAt.method (h : SpineAt S R (methodTele f F) σ hs hs hs')
    (member : F.members[j]? = some M) (ctor : M.ctors[c]? = some C) :
    ∃ t u, hs.get (F.methodIndex j c) = some t ∧ hs'.get (F.methodIndex j c) = some u ∧
      Related S R ((methodType f F j c C).subst σ) t u := by
  suffices ∀ (cs : List (Nat × Nat × Ctor)) (i : Nat) (s s' : Tm),
      cs[i]? = some (j, c, C) →
      SpineAt S R (cs.map fun (m, k, D) => ⟨true, methodType f F m k D, false⟩) σ s s s' →
      ∃ t u, s.get i = some t ∧ s'.get i = some u ∧
        Related S R ((methodType f F j c C).subst σ) t u from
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
theorem SpineAt.motive (h : SpineAt S R (motiveTele f F l 0 F.members) σ ms ms ms')
    (member : F.members[j]? = some M) :
    ∃ t u, ms.get j = some t ∧ ms'.get j = some u ∧
      Related S R ((motiveType f F j M l).subst σ) t u := by
  suffices ∀ (members : List Member) (k : Nat) (b : Sub) (s s' : Tm) (i : Nat),
      (∀ n, b (n + k) = σ n) →
      SpineAt S R (motiveTele f F l k members) b s s s' →
      members[i]? = some M →
      ∃ t u, s.get i = some t ∧ s'.get i = some u ∧
        Related S R ((motiveType f F (k + i) M l).subst σ) t u by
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

/-- lookup in a tuple agrees with lookup in the substitution it supplies. -/
theorem Tm.spine_get {s t : Tm} (shape : s.IsSpine) (found : s.get j = some t) (b : Sub) :
    s.spineSub b (s.length - 1 - j) = t := by
  induction s generalizing j b <;> try cases found
  case cons x xs _ ih =>
    cases j with
    | zero =>
      cases found
      have e := Tm.spine_tail (s := xs) shape (Sub.cons t b) 0
      rw [Nat.zero_add] at e
      exact e
    | succ j =>
      change xs.spineSub (Sub.cons x b) (xs.length - (j + 1)) = _
      rw [show xs.length - (j + 1) = xs.length - 1 - j by omega]
      exact ih shape found _

/-- parameter and motive spines together give the base of the method types. -/
theorem LinkedFields.atMotives {Γ es ρ τ a b}
    (h : LinkedFields S R Γ es (ms.spineSub (p.spineSub blank)) a b)
    (ps : p.IsSpine) (m : ms.IsSpine) (l : Env S R Γ ρ σ) (r : Env S R Γ ρ τ) :
    SpineAt S R es ((ms.subst ρ).spineSub ((p.subst ρ).spineSub blank))
      (a.subst ρ) (a.subst σ) (b.subst τ) := by
  have out := h l r
  rw [spineSub_subst' ρ ms m, spineSub_subst' ρ p ps] at out
  exact out

end LambdaP.Full
