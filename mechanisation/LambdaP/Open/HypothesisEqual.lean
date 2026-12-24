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

variable {S : Place} {F : Family} {f l : Nat} {M : Member} {C : Ctor}
  {p p' q ms hs mt ht x y : Tm} {σ : Sub}

/-- **the recursion hypotheses of two related instances are equal.** -/
theorem Presentation.hypEqual (d : Presentation S f F) {before after k ds j' ix N}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N) {τ : Sub} {motive}
    (hp : Judg S S.ctx (.fields p (bound F.params) blank))
    (hpe : Judg S S.ctx (.fieldsEqual p q (bound F.params) blank))
    (hm : Judg S S.ctx (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hme : Judg S S.ctx (.fieldsEqual ms mt (motiveTele f F l 0 F.members) (p.spineSub blank)))
    (hhe : Judg S S.ctx (.fieldsEqual hs ht (methodTele f F) (ms.spineSub (p.spineSub blank))))
    (get : ms.get j' = some motive)
    (loc : Locals S F p q (before.filterMap Arg.ordinary?) σ τ)
    (hx : Typed S x (childType f p ds j' ix σ))
    (hxy : Equal S x y (childType f p ds j' ix σ)) :
    Equal S (hypLam f p ms hs σ ds j' ix x) (hypLam f q mt ht τ ds j' ix y)
      (hypType motive x ix σ ds) := by
  obtain ⟨valid, idx, major⟩ := d.hypPieces inM inC shape mj loc hx
  have move := under_typed (substTele σ 0 ds) S.ctx
  rw [substTele_length] at move
  have hp' := hp.rename move
  have hm' := hm.rename move
  have hpe' := hpe.rename move
  have hme' := hme.rename move
  have hhe' := hhe.rename move
  simp only [Form.rename, under_base, under_bases] at hp' hm' hpe' hme' hhe'
  have get' := get_rename (· + ds.length) ms _ _ get
  have idxEq : Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.fieldsEqual (ix.subst (Sub.upN ds.length σ)) (ix.subst (Sub.upN ds.length τ))
        (bound N.indices) ((under ds p).spineSub blank)) := by
    cases d.check with
    | intro _ _ _ _ uses =>
      have use := uses _ _ _ (.child inM inC shape mj)
      have sub : SubTyped S (Sub.upN ds.length σ)
          ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++ F.params.reverse)
          (bindCtx (substTele σ 0 ds) S.ctx) := by
        rw [List.reverse_append, List.append_assoc]
        have lifted := SubTyped.tele (σ := σ) ds 0 loc.env.typed
        rwa [Nat.zero_add] at lifted
      have eqs : SubEqual S (Sub.upN ds.length σ) (Sub.upN ds.length τ)
          ((before.filterMap Arg.ordinary? ++ ds.map Prod.snd).reverse ++ F.params.reverse)
          (bindCtx (substTele σ 0 ds) S.ctx) := by
        rw [List.reverse_append, List.append_assoc]
        have lifted := SubEqual.tele (σ := σ) (τ := τ) ds 0 loc.env.equal
        rwa [Nat.zero_add] at lifted
      have out := use.functional sub eqs
      simp only [Functional] at out
      have above := loc.left.under (ds.map Prod.snd)
      rw [List.length_map] at above
      rw [above.base] at out
      exact out
  have majorEq : Judg S (bindCtx (substTele σ 0 ds) S.ctx)
      (.equal (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))
        (apps (under ds y) (ds.map Prod.fst) (varSpine ds.length 0))
        (.data f j' (under ds p) (ix.subst (Sub.upN ds.length σ)))) := by
    have eqq : Judg S S.ctx (.equal x y ((pis (substTele σ 0 ds)
        (.data f j' (under ds p) (ix.subst (Sub.upN ds.length σ)))).rename (fun i => i))) := by
      rw [Tm.rename_id]; exact hxy
    have out := apply_domains_equal (r := fun i => i) valid
      (fun _ _ h => by rw [Tm.rename_id]; exact h) eqq
    rw [substTele_length, substTele_fst, renameTele_id, Ren.upN_id, Tm.rename_id] at out
    exact out
  have body := Judg.elimCong d.found mj get' hpe' hme' hhe' idxEq majorEq
  have ty := Judg.motive_result mj get' hp' hm' idx major
  have eq := TeleEq.substTele ds 0 (d.check.domains inM inC shape) loc.env.typed loc.env.equal
  exact Judg.lamsCong eq valid ⟨_, ty⟩ body

end LambdaP.Full.Open
