/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Eliminator

/-!
# computing at a witnessed constructor
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j l c : Nat} {M : Member} {C : Ctor}
  {p ms hs q mt ht ix iy s t a b u v w : Tm}

/-- the scrutinee agrees with the node at the parameters of the type. -/
theorem Presentation.standard (d : Presentation S R f F) (sig : Ordered S)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (pars : Parameters S R F p)
    (args : SpineAt S R (entries f F.params.length 0 C.args) (p.spineSub blank) a a a)
    (ep : Judg S [] (.fieldsEqual p u (bound F.params) blank))
    (red : Reduces S s (.con f j c u a) (.data f j p ix))
    (inds : SpineAt S R (bound M.indices) (p.spineSub blank)
      (resultIndices f F C p a) (resultIndices f F C p a) ix) :
    Related S R (.data f j p (resultIndices f F C p a)) (.con f j c p a) s := by
  have ty := d.check.form d.found mem pars.first.1 inds.first.1
  have pair := CheckedPair.ofEq sig (Judg.conCong d.found mem ctor ep args.second ty)
  have fields := (d.fields (before := []) pars
    ⟨M, List.mem_of_getElem? mem, C, List.mem_of_getElem? ctor, rfl⟩ (d.locals pars) args).1
  have e := d.dataEqual mem pars inds
  have rr := red.convert (.symm e)
  have same : Spines S (meaningOf S R) M.indices (p.spineSub blank)
      (resultIndices f F C p a) (resultIndices f F C p a) := ⟨_, _, inds.self.tele _⟩
  have node := pair.related (d.meaning mem pars inds.self)
    (.value mem ctor pars.second ep (.refl pair.left) (.refl pair.right) fields same same)
  exact (node.symm.expand (CheckedPair.ofEq sig rr.2.2).left rr).symm

/-- head reduction follows the major premise to the selected method. -/
theorem Steps.iota (found : S.families f = some F) (mem : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C) (get : hs.get (F.methodIndex j c) = some w)
    (h : Steps S s (.con f j c u a)) :
    Steps S (.elim f j p ms hs ix s) (elimReduct f F C p ms hs a w) := by
  have lift : ∀ t v, Steps S t v →
      Steps S (.elim f j p ms hs ix t) (.elim f j p ms hs ix v) := by
    intro t v r
    induction r with
    | refl => exact .refl _
    | step step _ ih => exact .step (.major step) ih
  exact (lift _ _ h).trans (.step (.iota found mem ctor get) (.refl _))

/-- a related pair of method applications yields a related pair of eliminations.
the index condition moves the result from the method to the scrutinee. -/
theorem CasesAt.iota {w'} (h : CasesAt S R f F l p ms hs q mt ht)
    (d : Presentation S R f F) (sig : Ordered S)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (inds : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy)
    (major : Equal S s t (.data f j p ix))
    (ep : Judg S [] (.fieldsEqual p u (bound F.params) blank))
    (one : Reduces S s (.con f j c u a) (.data f j p ix))
    (two : Reduces S t (.con f j c v b) (.data f j p ix))
    (args : SpineAt S R (entries f F.params.length 0 C.args) (p.spineSub blank) a a a)
    (result : Spines S (meaningOf S R) M.indices (p.spineSub blank) (resultIndices f F C p a) ix)
    (get : hs.get (F.methodIndex j c) = some w)
    (get' : ht.get (F.methodIndex j c) = some w')
    (method : Related S R (resultAt ms j (resultIndices f F C p a) (.con f j c p a))
      (elimReduct f F C p ms hs a w) (elimReduct f F C q mt ht b w')) :
    Related S R (resultAt ms j ix s) (.elim f j p ms hs ix s) (.elim f j q mt ht iy t) := by
  have index := d.spine h.params.self mem result
  have node := d.standard sig mem ctor h.params.self args ep one index
  have body := method.convert (h.self.result mem index node)
  have change := h.self.equal d.found mem inds.self one.2.2
  have step := Judg.iota d.found mem ctor get h.params.first.1.isSpine args.first.1.isSpine
    (change.endpoints sig .nil).2.1 body.checked.left
  exact body.contracts (.ofEq sig (h.equal d.found mem inds major)) (.trans change step)
    (one.1.iota d.found mem ctor get) (two.1.iota d.found mem ctor get')

end LambdaP.Full
