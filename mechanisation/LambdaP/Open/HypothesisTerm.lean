/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.MethodResult

/-!
# the recursion hypothesis for one recursive field

the reduct of the eliminator supplies, for each recursive field, an
abstraction over the domains of the field which calls the eliminator on the
field applied to them. this file states it and types it.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {F : Family} {f j l : Nat} {M : Member} {C : Ctor}
  {p p' ms hs x : Tm} {Γ Δ : Ctx} {σ : Sub}

/-- a term of the place under the binders of a telescope. -/
abbrev under (ds : List (Bool × Tm)) (t : Tm) : Tm := t.rename (· + ds.length)

/-- a parameter spine is read the same under more binders, after weakening. -/
theorem _root_.LambdaP.Full.Above.under {Δ : Ctx} (h : Above F p Δ σ) (ds : List Tm) :
    Above F (p.rename (· + ds.length)) (Δ ++ ds) (Sub.upN ds.length σ) := by
  unfold Above at h ⊢
  rw [List.length_append, ← varSpine_add, weaken_subst, h]

/-- the variables of a context are found again under the binders of a telescope. -/
theorem under_typed (ds : List (Bool × Tm)) (Γ : Ctx) :
    RenTyped (· + ds.length) Γ (bindCtx ds Γ) := by
  have h := RenTyped.over Γ (ds.map Prod.snd).reverse
  rwa [List.length_reverse, List.length_map] at h

/-- the base of a weakened spine. -/
theorem under_base (r : Ren) (p : Tm) :
    (fun i => (p.spineSub blank i).rename r) = (p.rename r).spineSub blank :=
  spineSub_rename r p blank

/-- the base of a weakened spine over a second spine. -/
theorem under_bases (r : Ren) (p ms : Tm) :
    (fun i => (ms.spineSub (p.spineSub blank) i).rename r) =
      (ms.rename r).spineSub ((p.rename r).spineSub blank) := by
  rw [spineSub_rename r ms, under_base]

/-- the type of a recursion hypothesis. -/
abbrev hypType (motive x ix : Tm) (σ : Sub) (ds : List (Bool × Tm)) : Tm :=
  pis (substTele σ 0 ds) (.app true (apps (under ds motive) [] (ix.subst (Sub.upN ds.length σ)))
    (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0)))

/-- the pieces of a recursion hypothesis: its domains are valid, its index
spine is typed and the field applied to the domain variables is a member. -/
theorem Presentation.hypPieces (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub}
    (loc : Locals S F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Valid S S.ctx (bound ((substTele σ 0 ds).map Prod.snd)) ∧
    Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.fields (ix.subst (Sub.upN ds.length σ)) (bound N.indices) ((under ds p).spineSub blank)) ∧
    Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.typed (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))
        (.data f j' (under ds p) (ix.subst (Sub.upN ds.length σ)))) := by
  have valid : Valid S S.ctx (bound ((substTele σ 0 ds).map Prod.snd)) :=
    Valid.substTele 0 (d.check.domains inM inC shape) loc.env.typed
  have idx : Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.fields (ix.subst (Sub.upN ds.length σ)) (bound N.indices)
        ((under ds p).spineSub blank)) := by
    cases d.check with
    | intro _ _ _ _ uses =>
      have use := uses _ _ _ (.child inM inC shape mj)
      have sub : SubTyped S (Sub.upN ds.length σ)
          ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++ F.params.reverse)
          (bindCtx (substTele σ 0 ds) S.ctx) := by
        rw [List.reverse_append, List.append_assoc]
        have lifted := SubTyped.tele (σ := σ) ds 0 loc.env.typed
        rwa [Nat.zero_add] at lifted
      have out := use.subst sub
      simp only [Form.subst] at out
      have above := loc.left.under (ds.map Prod.snd)
      rw [List.length_map] at above
      rw [above.base] at out
      exact out
  have major : Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.typed (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))
        (.data f j' (under ds p) (ix.subst (Sub.upN ds.length σ)))) := by
    have typed : Judg S S.ctx (.typed x ((pis (substTele σ 0 ds)
        (.data f j' (under ds p) (ix.subst (Sub.upN ds.length σ)))).rename (fun i => i))) := by
      rw [Tm.rename_id]; exact hx
    have out := apply_domains (r := fun i => i) valid
      (fun _ _ h => by rw [Tm.rename_id]; exact h) typed
    rw [substTele_length, substTele_fst, renameTele_id, Ren.upN_id, Tm.rename_id] at out
    exact out
  exact ⟨valid, idx, major⟩

/-- the body of a recursion hypothesis is an eliminator of the family, typed
under the instantiated domains at the result of the motive. -/
theorem Presentation.hypBody (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S S.ctx (.fields p (bound F.params) blank))
    (hm : Judg S S.ctx (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S S.ctx (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Valid S S.ctx (bound ((substTele σ 0 ds).map Prod.snd)) ∧
    IsType S (bindCtx (substTele σ 0 ds) S.ctx)
      (.app true (apps (under ds motive) [] (ix.subst (Sub.upN ds.length σ)))
        (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))) ∧
    Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.typed (.elim f j' (under ds p) (under ds ms) (under ds hs) (ix.subst (Sub.upN ds.length σ))
        (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0)))
        (.app true (apps (under ds motive) [] (ix.subst (Sub.upN ds.length σ)))
          (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0)))) := by
  obtain ⟨valid, idx, major⟩ := d.hypPieces inM inC shape mj loc hx
  have move := under_typed (substTele σ 0 ds) S.ctx
  rw [substTele_length] at move
  have hp' := hp.rename move
  have hm' := hm.rename move
  have hh' := hh.rename move
  simp only [Form.rename, under_base, under_bases] at hp' hm' hh'
  have get' := get_rename (· + ds.length) ms _ _ get
  exact ⟨valid, ⟨_, Judg.motive_result mj get' hp' hm' idx major⟩,
    Judg.elim d.found mj get' hp' hm' hh' idx major⟩

/-- **the recursion hypothesis of a recursive field is typed** at the product
over its domains, given a field of the instantiated type. -/
theorem Presentation.hypTyped (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S S.ctx (.fields p (bound F.params) blank))
    (hm : Judg S S.ctx (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S S.ctx (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Typed S (hypLam f p ms hs σ ds j' ix x) (hypType motive x ix σ ds) := by
  obtain ⟨valid, ty, body⟩ := d.hypBody inM inC shape mj hp hm hh get loc hx
  exact Judg.lams valid ty body

end LambdaP.Full.Open
