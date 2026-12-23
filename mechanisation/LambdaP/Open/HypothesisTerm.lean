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

variable {S : Signature} {F : Family} {f j l : Nat} {M : Member} {C : Ctor}
  {p p' ms hs x : Tm} {Γ Δ : Ctx} {σ : Sub}

/-- the closed pieces of a recursion hypothesis: its domains are valid, its index
spine is typed and the field applied to the domain variables is a member. -/
theorem Presentation.hypPieces (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (loc : Locals S F p p' (before.filterMap Arg.ordinary?) σ τ)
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
theorem Presentation.hypBody (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (hm : Judg S [] (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S [] (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S F p p' (before.filterMap Arg.ordinary?) σ τ)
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

/-- **the recursion hypothesis of a recursive field is typed** at the product
over its closed domains, given a closed field of the instantiated type. -/
theorem Presentation.hypTyped (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (hm : Judg S [] (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S [] (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S F p p' (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ)) :
    Typed S (hypLam f p ms hs σ ds j' ix x)
      (pis (substTele σ 0 ds)
        (.app true (apps motive [] (ix.subst (Sub.upN ds.length σ)))
          (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0)))) := by
  obtain ⟨valid, ty, body⟩ := d.hypBody inM inC shape mj hp hm hh get loc hx
  rw [hypLam_eq f p ms hs σ ds j' ix x hp.fields_scoped hm.fields_scoped hh.fields_scoped]
  exact Judg.lams valid ty body

end LambdaP.Full.Open
