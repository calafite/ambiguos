/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreeFields

/-!
# reading dependent field spines
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {f : Nat} {F : Family} {M : Member} {C : Ctor}
  {p a a' : Tm} {before rest : List Arg} {l r b : Sub} {n : Nest}

/-- read both ambient field spines into one tree. the prefix spelling is
built from left to right. ordinary arguments extend both substitutions. -/
theorem Presentation.readFields (d : Presentation S R f F) (world : TreeWorld U S R)
    (found : U.families f = some F) (params : Parameters S R F p)
    (m : M ∈ F.members) (c : C ∈ M.ctors)
    (below : Below U S R n) (level : familyNest S (meaningOf S R) F p = n)
    (shape : C.args = before ++ rest)
    (trail : Trail U f F C before b) (seen : Seen S R p before b)
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) l b)
    (direct : Direct (Visit U S R n) rest a)
    (rel : DataRel S (meaningOf S R) f F p (.fields rest l r a a')) :
    FieldReading U S R f F p before rest l b a a' := by
  induction rest generalizing before l r b a a' with
  | nil =>
    cases rel
    refine ⟨_, _, _, _, .nil, .nil, .nil, .deepNil, .deepNil, .nil, .nil, ?_⟩
    intro z _ tree _ _
    cases tree
    exact .nil
  | cons arg rest ih =>
    have next : C.args = (before ++ [arg]) ++ rest := by simp [shape]
    have focus := (trail.head shape).2
    cases arg with
    | ordinary k T =>
      cases rel with
      | @ordinary _ _ _ _ _ x y s t e tail =>
        have decl := Declared.ordinary m c shape
        have sem : Linked S R (argContext F before) (.sort (d.level _ T)) T T := (d.types _ _ decl).2
        have change := sem loc.env.left loc.env
        have pair : Related S R (T.subst l) x y := ⟨_, _, change.meanings.1, e⟩
        obtain ⟨z, u, v, w, tree, ty, link, dx, dy, cu, cv, compare⟩ :=
          seen.visit below level decl focus (pair.convert change)
        have form : IsType U (argContext F before) T := by
          cases world.prev.checked.family found with
          | intro _ _ _ types _ => exact ⟨_, types _ _ decl⟩
        have old := link.convert change.symm
        have out := ih next (trail.ordinary form ty) (seen.snoc link.right)
          (loc.extend d m c shape old) direct tail
        unfold FieldReading at out
        rw [ordinals_snoc] at out
        obtain ⟨zs, us, vs, ws, trees, tys, links, ds, dt, cus, cvs, comps⟩ := out
        refine ⟨_, _, _, _, .cons tree trees, .cons ty tys, .cons pair.left old links,
          .deepCons dx ds, .deepCons dy dt, .cons cu cus, .cons cv cvs, ?_⟩
        intro q r' canonical other qr
        cases canonical with
        | @cons q _ _ _ head endTree =>
          cases qr with
          | ordinary qe qt =>
            have move := sem other.env.left other.env
            have qrel : Related S R (T.subst r') q q := by
              have key := move.meanings.2
              rw [← key.chosen] at key
              exact ⟨_, _, key, qe⟩
            have new := (compare q head ((qrel.convert move.symm).convert change)).convert change.symm
            exact .cons pair.left new (comps endTree (other.extend d m c shape new) qt)
    | recursive k ds j ix =>
      obtain rfl := trail.direct world shape
      have original := rel
      cases rel with
      | @recursive _ _ _ _ _ _ _ x y s t _ _ tail =>
        obtain ⟨pair, change, nest⟩ := d.directField params m c shape loc original
        obtain ⟨z, u, v, w, tree, ty, link, dx, dy, cu, cv, compare⟩ :=
          direct.1 focus (pair.convert change) (nest.trans level)
        have old := link.convert change.symm
        have out := ih next trail.recursive seen.skip loc.recursive direct.2 tail
        unfold FieldReading at out
        rw [ordinals_snoc] at out
        obtain ⟨zs, us, vs, ws, trees, tys, links, ds, dt, cus, cvs, comps⟩ := out
        refine ⟨_, _, _, _, .cons tree trees, .cons ty tys, .cons pair.left old links,
          .deepCons dx ds, .deepCons dy dt, .cons cu cus, .cons cv cvs, ?_⟩
        intro q r' canonical other qr
        cases canonical with
        | cons head endTree =>
          have both := d.directField params m c shape other.symm qr
          have new := (compare _ head ((both.1.convert both.2.1).convert change)).convert change.symm
          cases qr with
          | recursive _ _ qt => exact .cons pair.left new (comps endTree other.recursive qt)

end LambdaP.Full
