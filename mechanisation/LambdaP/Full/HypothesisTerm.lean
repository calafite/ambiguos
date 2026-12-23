/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TeleSubst

/-!
# the recursion hypothesis for one recursive field

the reduct of the eliminator supplies, for each recursive field, an
abstraction over the domains of the field which calls the eliminator on the
field applied to them. this file states it and types it.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j l : Nat} {M : Member} {C : Ctor}
  {p ms hs x : Tm} {Γ Δ : Ctx} {σ : Sub}

/-- the recursion hypothesis of one recursive field at closing substitution. -/
def hypLam (f : Nat) (params motives methods : Tm) (σ : Sub) (ds : List (Bool × Tm))
    (j : Nat) (ix field : Tm) : Tm :=
  lams (substTele σ 0 ds)
    (.elim f j (params.rename (· + ds.length)) (motives.rename (· + ds.length))
      (methods.rename (· + ds.length)) (ix.subst (Sub.upN ds.length σ))
      (apps (field.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0)))

/-- instantiating a telescope keeps its length. -/
theorem substTele_length (σ : Sub) (t : Nat) (ds : List (Bool × Tm)) :
    (substTele σ t ds).length = ds.length := by
  induction ds generalizing t with
  | nil => rfl
  | cons head ds ih => obtain ⟨k, A⟩ := head; simp [LambdaP.Full.substTele, ih]

/-- instantiating a telescope keeps its marks. -/
theorem substTele_fst (σ : Sub) (t : Nat) (ds : List (Bool × Tm)) :
    (substTele σ t ds).map Prod.fst = ds.map Prod.fst := by
  induction ds generalizing t with
  | nil => rfl
  | cons head ds ih => obtain ⟨k, A⟩ := head; simp [LambdaP.Full.substTele, ih]

/-- the typed substitution lifts under a closed telescope of binders. -/
theorem SubTyped.tele {σ : Sub} (ds : List (Bool × Tm)) (t : Nat) {Δ Γ : Ctx}
    (sub : SubTyped S (Sub.upN t σ) Δ Γ) :
    SubTyped S (Sub.upN (t + ds.length) σ) ((ds.map Prod.snd).reverse ++ Δ)
      (((substTele σ t ds).map Prod.snd).reverse ++ Γ) := by
  induction ds generalizing t Δ Γ with
  | nil => exact sub
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    have next := ih (t + 1) (sub.up A)
    rw [show t + 1 + ds.length = t + (ds.length + 1) by omega] at next
    simpa [substTele, List.reverse_cons] using next

/-- a closed spine of parameters is read the same under more binders. -/
theorem Above.upN (h : Above F p Δ σ) (closed : p.Scoped 0) (ds : List Tm) :
    Above F p (Δ ++ ds) (Sub.upN ds.length σ) := by
  unfold Above at h ⊢
  rw [List.length_append, ← varSpine_add, weaken_subst, h, closed_rename closed]

/-- the identity renaming under binders. -/
theorem Ren.upN_id (n : Nat) : Ren.upN n (fun i => i) = fun i => i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Ren.upN, ih]; funext i; cases i <;> rfl

/-- the identity renaming on a telescope. -/
theorem renameTele_id (ds : List (Bool × Tm)) (t : Nat) :
    renameTele (fun i => i) t ds = ds := by
  induction ds generalizing t with
  | nil => rfl
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    simp only [renameTele, Ren.upN_id, Tm.rename_id, ih]

/-- the closed pieces of a recursion hypothesis: its domains are valid, its index
spine is typed and the field applied to the domain variables is a member. -/
theorem Presentation.hypPieces (d : Presentation S R f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (loc : Locals S R F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Valid S [] (bound ((substTele σ 0 ds).map Prod.snd)) ∧
    Judg S (bindCtx (substTele σ 0 ds) [])
      (.fields (ix.subst (Sub.upN ds.length σ)) (bound N.indices) (p.spineSub blank)) ∧
    Judg S (bindCtx (substTele σ 0 ds) [])
      (.typed (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (.data f j' p (ix.subst (Sub.upN ds.length σ)))) := by
  have cp : p.Scoped 0 := hp.fields_scoped
  have valid : Valid S [] (bound ((substTele σ 0 ds).map Prod.snd)) :=
    Valid.substTele 0 (d.check.domains inM inC shape) loc.env.typed
  have idx : Judg S (bindCtx (substTele σ 0 ds) [])
      (.fields (ix.subst (Sub.upN ds.length σ)) (bound N.indices) (p.spineSub blank)) := by
    cases d.check with
    | intro _ _ _ _ uses =>
      have use := uses _ _ _ (.child inM inC shape mj)
      have sub : SubTyped S (Sub.upN ds.length σ)
          ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++ F.params.reverse)
          (bindCtx (substTele σ 0 ds) []) := by
        rw [List.reverse_append, List.append_assoc]
        have lifted := SubTyped.tele (σ := σ) ds 0 loc.env.typed
        rwa [Nat.zero_add] at lifted
      have out := use.subst sub
      simp only [Form.subst] at out
      have above := loc.left.upN cp (ds.map Prod.snd)
      rw [List.length_map] at above
      rw [above.base] at out
      exact out
  have major : Judg S (bindCtx (substTele σ 0 ds) [])
      (.typed (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (.data f j' p (ix.subst (Sub.upN ds.length σ)))) := by
    unfold childType at hx
    rw [closed_rename cp] at hx
    have typed : Judg S [] (.typed x ((pis (substTele σ 0 ds)
        (.data f j' p (ix.subst (Sub.upN ds.length σ)))).rename (fun i => i))) := by
      rw [Tm.rename_id]; exact hx
    have out := apply_domains (r := fun i => i) valid (fun _ _ h => by cases h) typed
    rw [substTele_length, substTele_fst, renameTele_id, Ren.upN_id, Tm.rename_id] at out
    exact out
  exact ⟨valid, idx, major⟩

/-- the body of a recursion hypothesis is an eliminator of the family, typed
under the instantiated domains at the result of the motive. -/
theorem Presentation.hypBody (d : Presentation S R f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (hm : Judg S [] (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S [] (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S R F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Valid S [] (bound ((substTele σ 0 ds).map Prod.snd)) ∧
    IsType S (bindCtx (substTele σ 0 ds) [])
      (.app true (apps motive [] (ix.subst (Sub.upN ds.length σ)))
        (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))) ∧
    Judg S (bindCtx (substTele σ 0 ds) [])
      (.typed (.elim f j' p ms hs (ix.subst (Sub.upN ds.length σ))
        (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0)))
        (.app true (apps motive [] (ix.subst (Sub.upN ds.length σ)))
          (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0)))) := by
  obtain ⟨valid, idx, major⟩ := d.hypPieces inM inC shape mj hp loc hx
  have hp' : Judg S (bindCtx (substTele σ 0 ds) []) (.fields p (bound F.params) blank) :=
    hp.inContextFields
  have hm' := hm.inContextFields (Γ := bindCtx (substTele σ 0 ds) [])
  have hh' := hh.inContextFields (Γ := bindCtx (substTele σ 0 ds) [])
  exact ⟨valid, ⟨_, Judg.motive_result mj get hp' hm' idx major⟩,
    Judg.elim d.found mj get hp' hm' hh' idx major⟩

/-- the recursion hypothesis of a closed instance, with closed parts unshifted. -/
theorem hypLam_eq (f : Nat) (P MS HS : Tm) (σ : Sub) (ds : List (Bool × Tm)) (j : Nat)
    (ix field : Tm) (cp : P.Scoped 0) (cm : MS.Scoped 0) (ch : HS.Scoped 0) :
    hypLam f P MS HS σ ds j ix field = lams (substTele σ 0 ds)
      (.elim f j P MS HS (ix.subst (Sub.upN ds.length σ))
        (apps (field.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))) := by
  unfold hypLam
  rw [closed_rename cp, closed_rename cm, closed_rename ch]

/-- **the recursion hypothesis of a recursive field is typed** at the product
over its closed domains, given a closed field of the instantiated type. -/
theorem Presentation.hypTyped (d : Presentation S R f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (hm : Judg S [] (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S [] (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S R F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Typed S (hypLam f p ms hs σ ds j' ix x)
      (pis (substTele σ 0 ds)
        (.app true (apps motive [] (ix.subst (Sub.upN ds.length σ)))
          (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0)))) := by
  obtain ⟨valid, ty, body⟩ := d.hypBody inM inC shape mj hp hm hh get loc hx
  rw [hypLam_eq f p ms hs σ ds j' ix x hp.fields_scoped hm.fields_scoped hh.fields_scoped]
  exact Judg.lams valid ty body

end LambdaP.Full
