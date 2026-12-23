/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.NodeFields

/-!
# constructor interpretation
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j c : Nat} {M : Member} {C : Ctor}
  {p q a b : Tm} {Γ : Ctx}

/-- constructor arguments form a spine through any number of conversions. -/
theorem Judg.conShape {A} (h : Judg S Γ (.typed (.con f j c p a) A)) : a.IsSpine := by
  generalize shape : Form.typed (.con f j c p a) A = J at h
  induction h generalizing A <;> cases shape
  case con => solve_by_elim [Judg.isSpine]
  case conv => solve_by_elim

/-- build a node at the result indices of the first constructor.
the two parameter equalities are recorded before dropping the parameters. -/
theorem Presentation.nodeAt (d : Presentation S R f F) (mem : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C)
    (params : SpineAt S R (bound F.params) blank p p q)
    (args : SpineAt S R (entries f F.params.length 0 C.args) (p.spineSub blank) a a b)
    (pair : CheckedPair S (.data f j p (resultIndices f F C p a))
      (.con f j c p a) (.con f j c q b)) :
    Related S R (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con f j c q b) := by
  have m := List.mem_of_getElem? mem
  have t := List.mem_of_getElem? ctor
  obtain ⟨fields, loc⟩ := d.fields (before := []) params.self ⟨M, m, C, t, rfl⟩
    (d.locals params.self) args
  have inds := d.indices (.result m t) loc.env loc.left
  have rel : Spines S (meaningOf S R) M.indices (p.spineSub blank)
      (resultIndices f F C p a) (resultIndices f F C p b) := ⟨_, _, inds.tele _⟩
  have back := rel.flip (d.coherent params.self) (covered_indices mem)
  exact pair.related (d.meaning mem params.self inds.self)
    (.value mem ctor params.first.2 params.second (.refl pair.left) (.refl pair.right)
      fields ⟨_, _, inds.self.tele _⟩ back)

/-- constructor formation and congruence at two arbitrary substitutions. -/
theorem Presentation.node (d : Presentation S R f F) (sig : Ordered S)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (eq : Judg S Γ (.equal (.con f j c p a) (.con f j c q b)
      (.data f j p (resultIndices f F C p a))))
    (params : LinkedFields S R Γ (bound F.params) blank p q)
    (args : LinkedFields S R Γ (entries f F.params.length 0 C.args) (p.spineSub blank) a b) :
    Linked S R Γ (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con f j c q b) := by
  intro ρ σ τ l r
  have left := (eq.endpoints sig l.formed).1
  have ps : p.IsSpine := by
    obtain ⟨_, form⟩ := (eq.endpoints sig l.formed).2.2
    exact form.dataShape.1
  have pars := params l r
  have fields := args.atParams ps l r
  have one := (Judg.reflexive left).instances sig l.left l
  have two := eq.instances sig l.left r
  simp only [Tm.subst, resultIndices_subst ρ _ _ _ _ _ ps left.conShape] at one two ⊢
  exact (d.nodeAt mem ctor pars.swap.base fields.swap.base one).symm.trans
    (d.nodeAt mem ctor pars.base fields.base two)

end LambdaP.Full
