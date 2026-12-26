/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreeNode

/-!
# reading at arbitrary parameter and index spellings
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {f j c : Nat} {F : Family} {M : Member}
  {C : Ctor} {p q ix a x y A : Tm} {n : Nest}

/-- expose the data relation at the parameters of a closed prefix type. -/
theorem TreeWorld.data (world : TreeWorld U S R) (found : U.families f = some F)
    (mem : F.members[j]? = some M) (eq : Equal U A (.data f j p ix) (.sort F.level))
    (rel : Related S R A x y) :
    DataRel S (meaningOf S R) f F p (.value j ix x y) := by
  obtain ⟨d⟩ := (world.prev.checked.family found).presentation world.ext world.model
    (world.ext.families found)
  obtain ⟨dp, di⟩ := ((eq.endpoints world.prev .nil).2.1.dataInv found mem)
  have meaning := d.meaning mem (world.fields dp) (world.fields di)
  exact ((rel.convert (world.equal eq)).atMeaning meaning).2.2.2

/-- revisit the same constructor using the spelling of the first order
path. head determinism identifies the fields and hence the recursive visits. -/
theorem TreeWorld.revisit (world : TreeWorld U S R) (below : Below U S R n)
    (family : U.families f = some F) (member : F.members[j]? = some M)
    (slot : M.ctors[c]? = some C)
    (step : Steps S x (.con f j c q a)) (direct : Direct (Visit U S R n) C.args a) :
    Visit U S R n x := by
  intro A y fo rel level
  rcases fo.head world.prev with e | ⟨g, G, i, N, p, ix, found, mem, eq, trails⟩
  · exact (Reading.literal (rel.convert (world.equal e))).back world e
  obtain ⟨d⟩ := (world.prev.checked.family found).presentation world.ext world.model
    (world.ext.families found)
  obtain ⟨dp, di⟩ := ((eq.endpoints world.prev .nil).2.1.dataInv found mem)
  have meaning := d.meaning mem (world.fields dp) (world.fields di)
  have nest := (world.equal eq).nest.symm.trans level
  rw [meaning.chosen] at nest
  have data := world.data found mem eq rel
  cases data with
  | value m ctor ep _ l r fields inds _ =>
    cases Steps.unique S step trivial (by trivial) l.1
    rw [family] at found
    cases found
    rw [member] at mem m
    cases mem
    cases m
    rw [slot] at ctor
    cases ctor
    exact (d.readNode world family member slot dp di (trails C (List.mem_of_getElem? slot))
      below nest direct ep l r fields inds).back world eq

/-- the direct-child induction at one fixed nesting of ordinary fields. -/
theorem TreeWorld.visit (world : TreeWorld U S R) (below : Below U S R n) (x : Tm) :
    Visit U S R n x := by
  intro A y fo rel level
  rcases fo.head world.prev with e | ⟨f, F, j, M, p, ix, found, mem, eq, _⟩
  · exact (Reading.literal (rel.convert (world.equal e))).back world e
  have data := world.data found mem eq rel
  have visit : Visit U S R n x :=
    data.direct (P := Visit U S R n) fun member ctor step direct =>
      world.revisit below found member ctor step direct
  exact visit fo rel level

/-- **tree reading at an arbitrary first order instance.** ordinary fields
descend in the nesting of the meaning, direct children in the witness tree. -/
theorem TreeWorld.read (world : TreeWorld U S R) (fo : Focus U A) (rel : Related S R A x y) :
    Reading U S R A x y := by
  suffices ∀ n x, Visit U S R n x from this _ x fo rel rfl
  intro n
  induction n with
  | leaf => exact world.visit trivial
  | node children ih => exact world.visit ih

end LambdaP.Full
