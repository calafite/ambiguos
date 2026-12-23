/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreeOrder

/-!
# the field telescope at two spellings
-/

namespace LambdaP.Full

/-- the earlier ordinary arguments are a witnessed spine at the prefix base. -/
def Seen (S : Signature) (R : Runtime) (p : Tm) (before : List Arg) (l : Sub) : Prop :=
  ∃ a, Tele S (meaningOf S R) (before.filterMap Arg.ordinary?)
    (p.spineSub blank) (p.spineSub blank) a a l l

/-- reading a constructor telescope with the prefix base and the base on
the left of the relation. comparison allows a third spelling. -/
def FieldReading (U S : Signature) (R : Runtime) (f : Nat) (F : Family) (p : Tm)
    (before rest : List Arg) (l b : Sub) (a a' : Tm) : Prop :=
  let es := entries f F.params.length (ordinals before) rest
  ∃ t u v w, Canonical U true t w ∧ Judg U [] (.fields t es b) ∧
    SpineAt S R es l a a t ∧ Red S .deep a u ∧ Red S .deep a' v ∧
    Canonical S true u w ∧ Canonical S true v w ∧
    ∀ {z r}, Canonical S true z w →
      Locals S R F p p (before.filterMap Arg.ordinary?) l r →
      DataRel S (meaningOf S R) f F p (.fields rest r r z z) →
      SpineAt S R es l a a z

variable {U S : Signature} {R : Runtime} {f j : Nat} {F : Family} {M : Member} {C : Ctor}
  {p ix x y a a' : Tm} {before rest : List Arg} {l r b : Sub} {n : Nest} {k : Bool}

/-- passing a canonical ordinary argument extends the witnessed spine. -/
theorem Seen.snoc {T} (h : Seen S R p before b) (arg : Related S R (T.subst b) x x) :
    Seen S R p (before ++ [.ordinary k T]) (Sub.cons x b) := by
  obtain ⟨a, tele⟩ := h
  unfold Seen
  rw [List.filterMap_append]
  exact ⟨_, tele.append (.cons arg.chosen .nil)⟩

/-- moving past a recursive argument leaves the spine unchanged. -/
theorem Seen.skip (h : Seen S R p before b) :
    Seen S R p (before ++ [.recursive k [] j ix]) b := by
  simpa only [Seen, List.filterMap_append, List.filterMap_cons, Arg.ordinary?,
    List.filterMap_nil, List.append_nil] using h

/-- the induction hypothesis at an ordinary field. -/
theorem Seen.visit {T} (h : Seen S R p before b)
    (below : Below U S R n) (eq : familyNest S (meaningOf S R) F p = n)
    (decl : Declared F (before.filterMap Arg.ordinary?) T)
    (fo : Focus U (T.subst b)) (rel : Related S R (T.subst b) x y) : Reading U S R (T.subst b) x y := by
  obtain ⟨a, tele⟩ := h
  exact below.field eq decl ⟨_, _, tele⟩ x fo rel
    (by rw [← tele.extends_.1])

/-- at a direct child the domain tuple is empty, so its field relation is
the data relation of the corresponding member. -/
theorem Presentation.directField (d : Presentation S R f F) (params : Parameters S R F p)
    (m : M ∈ F.members) (c : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k [] j ix :: rest)
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) l r)
    (rel : DataRel S (meaningOf S R) f F p
      (.fields (.recursive k [] j ix :: rest) l b (.cons x a) (.cons y a'))) :
    let A := (Arg.recursive k [] j ix).type f F.params.length (ordinals before)
    Related S R (A.subst l) x y ∧ Related S R (.sort F.level) (A.subst l) (A.subst r) ∧
      (meaningOf S R (A.subst r)).nest = familyNest S (meaningOf S R) F p := by
  obtain ⟨N, mem⟩ := d.target m c shape
  have use := IndexUse.child m c shape mem
  rw [List.map_nil, List.append_nil] at use
  have inds := d.indices use loc.env loc.left
  have types := d.related mem params inds
  have sem := d.meaning mem params inds.self
  dsimp only
  rw [show ordinals before = (before.filterMap Arg.ordinary?).length from rfl,
    loc.left.child, loc.right.child]
  have direct (σ : Sub) : childType f p [] j ix σ = .data f j p (ix.subst σ) := by
    simp only [childType, substTele, pis, List.length_nil, Nat.add_zero, Tm.rename_id, Sub.upN]
  rw [direct, direct]
  refine ⟨?_, types, types.nest.symm.trans ?_⟩
  · cases rel with
    | recursive child typed =>
      rw [direct] at typed
      exact CheckedPair.related ⟨typed.1, typed.2.1, typed.2.2.1⟩ sem (child _ _ _ _ .nil)
  · rw [sem.chosen]; rfl

/-- the first order condition excludes every nonempty domain telescope. -/
theorem Trail.direct {ds} (h : Trail U f F C before b) (world : TreeWorld U S R)
    (shape : C.args = before ++ .recursive k ds j ix :: rest) :
    ds = [] := by
  have fo := (h.head shape).2
  cases ds with
  | nil => rfl
  | cons d ds =>
    obtain ⟨mark, A⟩ := d
    exact (Focus.no_product (k := mark) (A := A.subst b)
      (B := (pis ds (.data f j (varSpine F.params.length (ordinals before + (ds.length + 1))) ix)).subst b.up)
      fo world).elim

end LambdaP.Full
