/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.HypothesisEqual

/-!
# the recursion hypotheses of related fields are related

a recursion hypothesis is an abstraction over the domains of its field. it is
related to the hypothesis of the other instance at the product over the
domains because every related tuple of arguments gives related eliminator
calls, by the induction on the relation of the scrutinees.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {F : Family} {f : Nat}

/-- the eliminator statement at one major premise, for fixed arguments. -/
def ElimAt (S : Place) (f : Nat) (F : Family) (p ms hs q mt ht : Tm)
    (j : Nat) (ix s t : Tm) : Prop :=
  ∀ {N iy}, F.members[j]? = some N →
    SpineAt S (bound N.indices) (p.spineSub blank) ix ix iy →
    Equal S s t (.data f j p ix) →
    Related S (resultAt ms j ix s) (.elim f j p ms hs ix s) (.elim f j q mt ht iy t)

/-- a related telescope of arguments is a typed spine. -/
theorem Tele.fields {Φ : Tm → Sem} {ts : List Tm} {b b' z z' c c'}
    (h : Tele S Φ ts b b' z z' c c') : Judg S S.ctx (.fields z (LambdaP.Full.bound ts) b) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.1 ih

/-- a related telescope of arguments is a pair of equal spines. -/
theorem Tele.fieldsEqual {Φ : Tm → Sem} {ts : List Tm} {b b' z z' c c'}
    (h : Tele S Φ ts b b' z z' c c') :
    Judg S S.ctx (.fieldsEqual z z' (LambdaP.Full.bound ts) b) := by
  induction h with
  | nil => exact .nilEq
  | cons e _ ih => exact .consEq e.2.2.1 ih

/-- the two spines of a related telescope have the length of the telescope. -/
theorem Tele.shape {Φ : Tm → Sem} {ts : List Tm} {b b' z z' c c'}
    (h : Tele S Φ ts b b' z z' c c') :
    z.IsSpine ∧ z'.IsSpine ∧ z.length = ts.length ∧ z'.length = ts.length := by
  induction h with
  | nil => exact ⟨trivial, trivial, rfl, rfl⟩
  | cons _ _ ih => exact ⟨ih.1, ih.2.1, by simp [Tm.length, ih.2.2.1], by simp [Tm.length, ih.2.2.2]⟩

/-- **a related telescope over instances is a related telescope over the
declaration.** the instances are the declaration under a substitution. -/
theorem Tele.ofInstance {Φ : Tm → Sem} (l : Sub) (ds : List (Bool × Tm)) :
    ∀ (t : Nat) {b b₂ b' b₂' : Sub} {z z' c c'},
      (∀ A : Tm, (A.subst (Sub.upN t l)).subst b = A.subst b₂) →
      Tele S Φ ((LambdaP.Full.substTele l t ds).map Prod.snd) b b' z z' c c' →
      ∃ c₂ c₂', Tele S Φ (ds.map Prod.snd) b₂ b₂' z z' c₂ c₂' := by
  induction ds with
  | nil =>
    intro t b b₂ b' b₂' z z' c c' hb w
    cases w
    exact ⟨b₂, b₂', .nil⟩
  | cons head ds ih =>
    obtain ⟨k, A⟩ := head
    intro t b b₂ b' b₂' z z' c c' hb w
    simp only [LambdaP.Full.substTele, List.map_cons] at w
    cases w with
    | cons e rest =>
      rename_i x y s s'
      rw [hb A] at e
      obtain ⟨c₂, c₂', w'⟩ := ih (t + 1) (b := Sub.cons x b) (b₂ := Sub.cons x b₂)
        (b₂' := Sub.cons y b₂') (subst_up_cons x hb) rest
      exact ⟨c₂, c₂', .cons e w'⟩

/-- a weakened term is found again after its binders are instantiated. -/
theorem under_subst (ds : List (Bool × Tm)) (t : Tm) {z : Tm} (zsp : z.IsSpine)
    (zlen : z.length = ds.length) : (under ds t).subst (z.spineSub Tm.var) = t := by
  unfold under
  rw [Tm.subst_rename, ← zlen]
  exact (congrArg (fun σ => t.subst σ) (funext (Tm.spine_tail zsp Tm.var))).trans (Tm.subst_var t)

/-- the body of a recursion hypothesis at a spine of arguments. -/
theorem hypBody_subst (f j : Nat) (P MS HS ix field : Tm) (σ : Sub) (ds : List (Bool × Tm))
    {z : Tm} (zsp : z.IsSpine) (zlen : z.length = ds.length) :
    (Tm.elim f j (under ds P) (under ds MS) (under ds HS) (ix.subst (Sub.upN ds.length σ))
      (apps (under ds field) (ds.map Prod.fst) (varSpine ds.length 0))).subst
        (z.spineSub Tm.var) =
      Tm.elim f j P MS HS (ix.subst (z.spineSub σ)) (apps field (ds.map Prod.fst) z) := by
  have vs : (varSpine ds.length 0).subst (z.spineSub Tm.var) = z := by
    rw [← zlen]; exact Tm.spine_vars zsp _
  have chain := subst_chain σ z 0 (b := Tm.var) (b₂ := σ) (fun A => Tm.subst_var _) zsp ix
  rw [Nat.zero_add, zlen] at chain
  simp only [Tm.subst]
  rw [apps_subst _ _ (vars_spine _ _), under_subst ds P zsp zlen, under_subst ds MS zsp zlen,
    under_subst ds HS zsp zlen, under_subst ds field zsp zlen, vs, chain]

/-- **the recursion hypotheses of related fields are related** at the product over
the domains, given the eliminator statement at every related tuple of arguments. -/
theorem Presentation.hypRelated (d : Presentation S f F) (sig : Ground S)
    {M : Member} {C : Ctor} {before after : List Arg} {k : Bool} {ds : List (Bool × Tm)}
    {j' : Nat} {ix : Tm} {N : Member} {lv : Nat} {p ms hs q mt ht motive x y : Tm}
    {l lq : Sub} {i : Nat} {SB : Sem}
    (inM : M ∈ F.members) (inC : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j' ix :: after)
    (mj : F.members[j']? = some N)
    (h : CasesAt S f F lv p ms hs q mt ht)
    (get : ms.get j' = some motive)
    (loc : Locals S F p q (before.filterMap Arg.ordinary?) l lq)
    (hx : Related S (childType f p ds j' ix l) x y)
    (ready : ∀ r z z' c c', Tele S (meaningOf S) (ds.map Prod.snd) l r z z' c c' →
      ElimAt S f F p ms hs q mt ht j' (ix.subst c) (LambdaP.Full.apps x (ds.map Prod.fst) z)
        (LambdaP.Full.apps y (ds.map Prod.fst) z'))
    (m : Meaning S i (hypType motive x ix l ds) SB) :
    Related S (hypType motive x ix l ds) (hypLam f p ms hs l ds j' ix x)
      (hypLam f q mt ht lq ds j' ix y) := by
  have hp := h.params.first.1
  have hm := h.motives.first.1
  have hh := h.methods.first.1
  have eq := d.hypEqual inM inC shape mj hp h.params.second hm h.motives.second
    h.methods.second get loc hx.checked.left hx.checked.equal
  obtain ⟨valid, ty, body⟩ := d.hypBody inM inC shape mj hp hm hh get loc hx.checked.left
  have pair := CheckedPair.ofEq sig eq
  have m' : Meaning S i ((hypType motive x ix l ds).subst Tm.var) SB := by
    rw [Tm.subst_var]; exact m
  have pair' : CheckedPair S ((hypType motive x ix l ds).subst Tm.var)
      (hypLam f p ms hs l ds j' ix x) (hypLam f q mt ht lq ds j' ix y) := by
    rw [Tm.subst_var]; exact pair
  have base : ∀ z z' c c', Tele S (meaningOf S) ((substTele l 0 ds).map Prod.snd)
      Tm.var Tm.var z z' c c' → ∀ {ν U},
      Meaning S ν ((Tm.app true (apps (under ds motive) [] (ix.subst (Sub.upN ds.length l)))
        (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))).subst c) U →
      CheckedPair S ((Tm.app true (apps (under ds motive) [] (ix.subst (Sub.upN ds.length l)))
        (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))).subst c)
        (apps (hypLam f p ms hs l ds j' ix x) ((substTele l 0 ds).map Prod.fst) z)
        (apps (hypLam f q mt ht lq ds j' ix y) ((substTele l 0 ds).map Prod.fst) z') →
      U.rel (apps (hypLam f p ms hs l ds j' ix x) ((substTele l 0 ds).map Prod.fst) z)
        (apps (hypLam f q mt ht lq ds j' ix y) ((substTele l 0 ds).map Prod.fst) z') := by
    intro z z' c c' w ν U mU pr
    obtain ⟨hc, hc'⟩ := w.extends_
    subst hc hc'
    obtain ⟨zsp, zsp', zlen, zlen'⟩ := w.shape
    rw [List.length_map, substTele_length] at zlen zlen'
    obtain ⟨c₂, c₂', w₂⟩ := Tele.ofInstance l ds 0 (b₂ := l) (b₂' := lq) (fun A => Tm.subst_var _) w
    obtain ⟨hc₂, hc₂'⟩ := w₂.extends_
    subst hc₂ hc₂'
    have ts := d.suffix (covered_domains inM inC shape)
    have env := w₂.env ts loc.env
    rw [← List.append_assoc, ← List.reverse_append] at env
    have top := loc.left.along w₂
    have inds := d.indices (.child inM inC shape mj) env top
    have chain := subst_chain l z 0 (b := Tm.var) (b₂ := l) (fun A => Tm.subst_var _) zsp
    have major : Equal S (apps x (ds.map Prod.fst) z) (apps y (ds.map Prod.fst) z')
        (.data f j' p (ix.subst (z.spineSub l))) := by
      have fn : Judg S S.ctx (.equal x y ((pis (substTele l 0 ds)
          (.data f j' (under ds p) (ix.subst (Sub.upN ds.length l)))).subst Tm.var)) := by
        rw [Tm.subst_var]; exact hx.checked.equal
      have app := Judg.apps_equal (σ := Tm.var) fn w.fieldsEqual
      rw [substTele_fst] at app
      have tyEq : (Tm.data f j' (under ds p) (ix.subst (Sub.upN ds.length l))).subst
          (z.spineSub Tm.var) = Tm.data f j' p (ix.subst (z.spineSub l)) := by
        have c := chain ix
        rw [Nat.zero_add, zlen] at c
        simp only [Tm.subst]
        rw [under_subst ds p zsp zlen, c]
      rw [tyEq] at app
      exact app
    have rel0 := ready lq z z' _ _ w₂ mj inds major
    have hix : ix.IsSpine := (d.check.indexShape (IndexUse.child inM inC shape mj)).1
    have hA : (Tm.app true (apps (under ds motive) [] (ix.subst (Sub.upN ds.length l)))
        (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))).subst
          (z.spineSub Tm.var) =
        resultAt ms j' (ix.subst (z.spineSub l)) (apps x (ds.map Prod.fst) z) := by
      have vs : (varSpine ds.length 0).subst (z.spineSub Tm.var) = z := by
        rw [← zlen]; exact Tm.spine_vars zsp _
      have c := chain ix
      rw [Nat.zero_add, zlen] at c
      simp only [Tm.subst]
      rw [apps_subst _ _ (hix.subst _), apps_subst _ _ (vars_spine _ _),
        under_subst ds motive zsp zlen, c, under_subst ds x zsp zlen, vs]
      unfold resultAt
      rw [get]
      rfl
    have rel1 : Related S ((Tm.app true (apps (under ds motive) []
        (ix.subst (Sub.upN ds.length l)))
        (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0))).subst (z.spineSub Tm.var))
        (Tm.elim f j' p ms hs (ix.subst (z.spineSub l)) (apps x (ds.map Prod.fst) z))
        (Tm.elim f j' q mt ht (ix.subst (z'.spineSub lq)) (apps y (ds.map Prod.fst) z')) := by
      rw [hA]; exact rel0
    have eL := Judg.lams_apps_equal (σ := Tm.var) valid ty body
      (fun _ _ v => by rw [Tm.subst_var]; exact .var v) w.fields
    have stepsL := Steps.lams_apps (S := S) (.elim f j' (under ds p) (under ds ms) (under ds hs)
      (ix.subst (Sub.upN ds.length l))
      (apps (under ds x) (ds.map Prod.fst) (varSpine ds.length 0)))
      (substTele l 0 ds) Tm.var z zsp (by rw [substTele_length]; exact zlen)
    have stepsR := Steps.lams_apps (S := S) (.elim f j' (under ds q) (under ds mt) (under ds ht)
      (ix.subst (Sub.upN ds.length lq))
      (apps (under ds y) (ds.map Prod.fst) (varSpine ds.length 0)))
      (substTele lq 0 ds) Tm.var z' zsp' (by rw [substTele_length]; exact zlen')
    rw [hypBody_subst f j' p ms hs ix x l ds zsp zlen, Tm.subst_var, substTele_fst] at eL stepsL
    rw [hypBody_subst f j' q mt ht ix y lq ds zsp' zlen', Tm.subst_var, substTele_fst] at stepsR
    rw [substTele_fst] at pr ⊢
    have fin := Related.contracts rel1 pr eL stepsL stepsR
    exact (fin.atMeaning mU).2.2.2
  have out := Related.tuples (τ := Tm.var) sig m' pair' base
  rw [Tm.subst_var] at out
  exact out

end LambdaP.Full.Open
