/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.NodeFields

/-!
# constructor interpretation
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {S : Place} {F : Family} {f j c : Nat} {M : Member} {C : Ctor}
  {p q a b : Tm} {Γ : Ctx}

/-- build a node at the result indices of the first constructor.
the two parameter equalities are recorded before dropping the parameters. -/
theorem Presentation.nodeAt (d : Presentation S f F) (mem : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C)
    (params : SpineAt S (bound F.params) blank p p q)
    (args : SpineAt S (entries f F.params.length 0 C.args) (p.spineSub blank) a a b)
    (pair : CheckedPair S (.data f j p (resultIndices f F C p a))
      (.con f j c p a) (.con f j c q b)) :
    Related S (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con f j c q b) := by
  have m := List.mem_of_getElem? mem
  have t := List.mem_of_getElem? ctor
  obtain ⟨fields, loc⟩ := d.fields (before := []) params.self ⟨M, m, C, t, rfl⟩
    (d.locals params.self) args
  have inds := d.indices (.result m t) loc.env loc.left
  have rel : Spines S (meaningOf S) M.indices (p.spineSub blank)
      (resultIndices f F C p a) (resultIndices f F C p b) := ⟨_, _, inds.tele _⟩
  have back := rel.flip (d.coherent params.self) (covered_indices mem)
  exact pair.related (d.meaning mem params.self inds.self)
    (.value mem ctor params.first.2 params.second (.refl pair.left) (.refl pair.right)
      fields ⟨_, _, inds.self.tele _⟩ back)

/-- constructor formation and congruence at two arbitrary substitutions. -/
theorem Presentation.node (d : Presentation S f F) (sig : Ground S)
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (eq : Judg S Γ (.equal (.con f j c p a) (.con f j c q b)
      (.data f j p (resultIndices f F C p a))))
    (params : LinkedFields S Γ (bound F.params) blank p q)
    (args : LinkedFields S Γ (entries f F.params.length 0 C.args) (p.spineSub blank) a b) :
    Linked S Γ (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con f j c q b) := by
  intro ρ σ τ l r
  have left := (eq.ends sig.tables l.formed).1
  have ps : p.IsSpine := by
    obtain ⟨_, form⟩ := (eq.ends sig.tables l.formed).2.2
    exact form.dataShape.1
  have pars := params l r
  have fields := args.atParams ps l r
  have one := (Judg.reflexive left).closings sig l.left l
  have two := eq.closings sig l.left r
  simp only [Tm.subst, resultIndices_subst ρ _ _ _ _ _ ps left.conShape] at one two ⊢
  exact (d.nodeAt mem ctor pars.swap.base fields.swap.base one).symm.trans
    (d.nodeAt mem ctor pars.base fields.base two)

end LambdaP.Full.Open
