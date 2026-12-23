/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreeWalk

/-!
# prefix representatives of constructor nodes
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {f j c : Nat} {F : Family} {M : Member} {C : Ctor}
  {p q p₁ p₂ ix a b t x y : Tm} {n : Nest}

/-- recomputing the result indices at related arguments preserves the index
condition of the node. -/
theorem Presentation.recompute (d : Presentation S R f F) (params : Parameters S R F p)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (args : SpineAt S R (entries f F.params.length 0 C.args) (p.spineSub blank) a a t)
    (inds : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix) :
    Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p t) ix := by
  have m := List.mem_of_getElem? mem
  have ct := List.mem_of_getElem? ctor
  have loc := (d.fields (before := []) params ⟨M, m, C, ct, rfl⟩ (d.locals params) args).2
  have indices := d.indices (.result m ct) loc.env loc.left
  have rel : Spines S (meaningOf S R) M.indices (p.spineSub blank)
      (resultIndices f F C p a) (resultIndices f F C p t) := ⟨_, _, indices.tele _⟩
  have co := d.coherent params
  exact (rel.flip co (covered_indices mem)).chain co (covered_indices mem) inds

/-- relate a value to a constructor spelling using the two typed parameter
equalities. the spelling need not have been used to interpret the family. -/
theorem Presentation.linkTree (d : Presentation S R f F) (sig : Ordered S)
    (params : Parameters S R F p) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (indices : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix ix)
    (ep : Judg S [] (.fieldsEqual p p₁ (bound F.params) blank))
    (red : Reduces S x (.con f j c p₁ a) (.data f j p ix))
    (inds : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix)
    (eq : Judg S [] (.fieldsEqual p q (bound F.params) blank))
    (args : SpineAt S R (entries f F.params.length 0 C.args) (p.spineSub blank) a a t) :
    Related S R (.data f j p ix) x (.con f j c q t) := by
  have idx := d.spine params mem inds
  have node := d.standard sig mem ctor params args.self ep red idx
  have form := d.check.form d.found mem params.first.1 idx.first.1
  have same := Judg.conCong d.found mem ctor eq args.second form
  have pair := CheckedPair.ofEq sig (Judg.convEq (Judg.trans (.symm node.checked.equal) same)
    (d.dataEqual mem params idx))
  have fields := (d.fields (before := []) params
    ⟨M, List.mem_of_getElem? mem, C, List.mem_of_getElem? ctor, rfl⟩ (d.locals params) args).1
  exact pair.related (d.meaning mem params indices)
    (.value mem ctor ep eq red (.refl pair.right) fields inds (d.recompute params mem ctor args inds))

/-- this is the use of reflection. a constructor is typed in the prefix at
its computed indices and needs conversion to the requested indices there. -/
theorem TreeWorld.constructor (world : TreeWorld U S R) (d : Presentation S R f F)
    (found : U.families f = some F) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg U [] (.fields p (bound F.params) blank))
    (di : Judg U [] (.fields ix (bound M.indices) (p.spineSub blank)))
    (dt : Judg U [] (.fields t (entries f F.params.length 0 C.args) (p.spineSub blank)))
    (inds : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p t) ix) :
    Typed U (.con f j c p t) (.data f j p ix) := by
  have check := world.prev.checked.family found
  have res := check.result_fields mem ctor dp dt
  have form := check.form found mem dp res
  have eq := world.indices found mem dp res di (d.spine (world.fields dp) mem inds)
  exact .conv (.con found mem ctor dp dt form)
    (.dataCong found mem ctorParams eq form)
where
  /-- the parameters here are fixed in the prefix. -/
  ctorParams : Judg U [] (.fieldsEqual p p (bound F.params) blank) := dp.fields_refl

/-- a node with readable children has a prefix representative at the
original argument type, and agrees with every witnessed spelling of its tree. -/
theorem Presentation.readNode (d : Presentation S R f F) (world : TreeWorld U S R)
    (found : U.families f = some F) (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (dp : Judg U [] (.fields p (bound F.params) blank))
    (di : Judg U [] (.fields ix (bound M.indices) (p.spineSub blank)))
    (trail : Trail U f F C [] (p.spineSub blank))
    (below : Below U S R n) (level : familyNest S (meaningOf S R) F p = n)
    (direct : Direct (Visit U S R n) C.args a)
    (ep : Judg S [] (.fieldsEqual p p₁ (bound F.params) blank))
    (left : Reduces S x (.con f j c p₁ a) (.data f j p ix))
    (right : Reduces S y (.con f j c p₂ b) (.data f j p ix))
    (rel : DataRel S (meaningOf S R) f F p
      (.fields C.args (p.spineSub blank) (p.spineSub blank) a b))
    (inds : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix) :
    Reading U S R (.data f j p ix) x y := by
  have params := world.fields dp
  have indices := world.fields di
  have m := List.mem_of_getElem? mem
  have ct := List.mem_of_getElem? ctor
  obtain ⟨t, u, v, w, tree, ty, link, l, r, cu, cv, compare⟩ :=
    d.readFields world found params m ct below level (before := []) rfl trail
      ⟨.nil, .nil⟩ (d.locals params) direct rel
  have kept : ∀ arg ∈ C.args, arg.kept = true := by
    obtain ⟨_, _, _, paths, _⟩ := trail
    intro arg h
    obtain ⟨before, rest, shape⟩ := List.append_of_mem h
    exact (paths _ _ _ shape).1
  have cp := (left.2.1.conInv d.found mem ctor).1
  have cq := (right.2.1.conInv d.found mem ctor).1
  have dt := world.constructor d found mem ctor dp di ty (d.recompute params mem ctor link inds)
  have target := d.linkTree world.ambient params mem ctor indices ep left inds params.second link
  refine ⟨_, _, _, _, .con found mem ctor kept dp.fields_scoped dp.isSpine tree, dt, target,
    left.1.deep (.deepCon l), right.1.deep (.deepCon r),
    .con d.found mem ctor kept cp.fields_scoped cp.isSpine cu,
    .con d.found mem ctor kept cq.fields_scoped cq.isSpine cv, ?_⟩
  intro z hz rz
  have node : DataRel S (meaningOf S R) f F p (.value j ix z z) :=
    (rz.atMeaning (d.meaning mem params indices)).2.2.2
  cases node with
  | @value _ _ _ _ k D N q t _ _ mem' ctor' eq _ red other more _ _ =>
    rw [mem] at mem'; cases mem'
    generalize label : tag f j c = tg at hz
    cases hz with
    | con _ _ _ _ _ _ body =>
      obtain ⟨rfl, rfl, rfl⟩ := tag_inj label
      cases red.1.of_value trivial
      cases other.1.of_value trivial
      rw [ctor] at ctor'; cases ctor'
      exact d.linkTree world.ambient params mem ctor indices ep left inds eq
        (compare body (d.locals params) more)

end LambdaP.Full
