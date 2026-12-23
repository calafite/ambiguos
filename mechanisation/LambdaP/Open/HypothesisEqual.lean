/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.HypothesisTerm

/-!
# equality of the recursion hypotheses of two related instances

the recursion hypotheses built from two related instances of a family are
judgementally equal at the product over the first instance. the proof is the
congruence of abstraction, of the eliminator and of application, with the
equal substitutions of the two local environments.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Signature} {F : Family} {f l : Nat} {M : Member} {C : Ctor}
  {p p' q ms hs mt ht x y : Tm} {σ : Sub}

/-- **the recursion hypotheses of two related instances are equal.** -/
theorem Presentation.hypEqual (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S [] (.fields p (bound F.params) blank))
    (hpe : Judg S [] (.fieldsEqual p q (bound F.params) blank))
    (hm : Judg S [] (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hme : Judg S [] (.fieldsEqual ms mt (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hh : Judg S [] (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (hhe : Judg S [] (.fieldsEqual hs ht (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (cq : q.Scoped 0) (cmt : mt.Scoped 0) (cht : ht.Scoped 0)
    (get : ms.get j' = some motive)
    (loc : Locals S F p q (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ))
    (hxy : Equal S x y (childType f p ds j' ix σ)) :
    Equal S (hypLam f p ms hs σ ds j' ix x) (hypLam f q mt ht τ ds j' ix y)
      (pis (substTele σ 0 ds)
        (.app true (apps motive [] (ix.subst (Sub.upN ds.length σ)))
          (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0)))) := by
  have cp : p.Scoped 0 := hp.fields_scoped
  have cm : ms.Scoped 0 := hm.fields_scoped
  have ch : hs.Scoped 0 := hh.fields_scoped
  obtain ⟨valid, idx, major⟩ := d.hypPieces inM inC shape mj hp loc hx
  have hp' : Judg S (bindCtx (substTele σ 0 ds) []) (.fields p (bound F.params) blank) :=
    hp.inContextFields
  have hm' := hm.inContextFields (Γ := bindCtx (substTele σ 0 ds) [])
  have hpe' := hpe.inContextEqual (Γ := bindCtx (substTele σ 0 ds) [])
  have hme' := hme.inContextEqual (Γ := bindCtx (substTele σ 0 ds) [])
  have hhe' := hhe.inContextEqual (Γ := bindCtx (substTele σ 0 ds) [])
  have idxEq : Judg S (bindCtx (substTele σ 0 ds) [])
      (.fieldsEqual (ix.subst (Sub.upN ds.length σ)) (ix.subst (Sub.upN ds.length τ))
        (bound N.indices) (p.spineSub blank)) := by
    cases d.check with
    | intro _ _ _ _ uses =>
      have use := uses _ _ _ (.child inM inC shape mj)
      have sub : SubTyped S (Sub.upN ds.length σ)
          ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++ F.params.reverse)
          (bindCtx (substTele σ 0 ds) []) := by
        rw [List.reverse_append, List.append_assoc]
        have lifted := SubTyped.tele (σ := σ) ds 0 loc.env.typed
        rwa [Nat.zero_add] at lifted
      have eqs : SubEqual S (Sub.upN ds.length σ) (Sub.upN ds.length τ)
          ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++ F.params.reverse)
          (bindCtx (substTele σ 0 ds) []) := by
        rw [List.reverse_append, List.append_assoc]
        have lifted := SubEqual.tele (σ := σ) (τ := τ) ds 0 loc.env.equal
        rwa [Nat.zero_add] at lifted
      have out := use.functional sub eqs
      simp only [Functional] at out
      have above := loc.left.upN cp (ds.map Prod.snd)
      rw [List.length_map] at above
      rw [above.base] at out
      exact out
  have majorEq : Judg S (bindCtx (substTele σ 0 ds) [])
      (.equal (apps (x.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (apps (y.rename (· + ds.length)) (ds.map Prod.fst) (varSpine ds.length 0))
        (.data f j' p (ix.subst (Sub.upN ds.length σ)))) := by
    unfold childType at hxy
    rw [closed_rename cp] at hxy
    have eqq : Judg S [] (.equal x y ((pis (substTele σ 0 ds)
        (.data f j' p (ix.subst (Sub.upN ds.length σ)))).rename (fun i => i))) := by
      rw [Tm.rename_id]; exact hxy
    have out := apply_domains_equal (r := fun i => i) valid (fun _ _ h => by cases h) eqq
    rw [substTele_length, substTele_fst, renameTele_id, Ren.upN_id, Tm.rename_id] at out
    exact out
  have body := Judg.elimCong d.found mj get hpe' hme' hhe' idxEq majorEq
  have ty := Judg.motive_result mj get hp' hm' idx major
  have eq := TeleEq.substTele ds 0 (d.check.domains inM inC shape) loc.env.typed loc.env.equal
  unfold hypLam
  rw [closed_rename cp, closed_rename cq, closed_rename cm, closed_rename cmt,
    closed_rename ch, closed_rename cht]
  exact Judg.lamsCong eq valid ⟨_, ty⟩ body

end LambdaP.Full.Open
