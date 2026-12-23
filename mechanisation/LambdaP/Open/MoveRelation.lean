/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.ParameterChange

/-!
# changing the parameters of a family relation
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

/-- the value case moves related indices. in the field case only the
first substitution determines the types. -/
def MoveAt (S : Signature) (f : Nat) (F : Family)
    (p q : Tm) : DataMode → Prop
  | .value j ix a b => ∀ {M iy}, F.members[j]? = some M →
      SpineAt S (bound M.indices) (p.spineSub blank) ix ix iy →
      DataRel S (meaningOf S) f F q (.value j iy a b)
  | .fields args l _ a b => ∀ before l' r', Inside F before args →
      Locals S F p q (before.filterMap Arg.ordinary?) l l' →
      DataRel S (meaningOf S) f F q (.fields args l' r' a b)

variable {S : Signature} {F : Family} {f j : Nat}
  {p q : Tm} {M : Member} {C : Ctor} {before rest : List Arg} {k : Bool}
  {ds : List (Bool × Tm)} {ix : Tm} {l r : Sub}

/-- passing an ordinary field extends the pair of local contexts. -/
theorem Locals.ordinary {x y t} (h : Locals S F p q (before.filterMap Arg.ordinary?) l r)
    (d : Presentation S f F) (mem : M ∈ F.members) (ctor : C ∈ M.ctors)
    (shape : C.args = before ++ .ordinary k t :: rest)
    (e : El S (meaningOf S (t.subst l)) (t.subst l) x y) :
    Locals S F p q ((before ++ [Arg.ordinary k t]).filterMap Arg.ordinary?)
      (Sub.cons x l) (Sub.cons x r) := by
  rw [List.filterMap_append]
  exact h.keep d (.ordinary mem ctor shape) e

/-- recursive fields leave the local contexts alone. -/
theorem Locals.recursive (h : Locals S F p q (before.filterMap Arg.ordinary?) l r) :
    Locals S F p q ((before ++ [Arg.recursive k ds j ix]).filterMap Arg.ordinary?) l r := by
  simpa [List.filterMap_cons, Arg.ordinary?] using h

/-- the family target in a recursive declaration exists. -/
theorem Presentation.target (d : Presentation S f F) (mem : M ∈ F.members)
    (ctor : C ∈ M.ctors) (shape : C.args = before ++ .recursive k ds j ix :: rest) :
    ∃ N, F.members[j]? = some N := by
  cases d.check with
  | intro valid _ _ _ _ =>
    exact ⟨_, List.getElem?_eq_getElem (valid M mem C ctor k ds j ix (by rw [shape]; simp))⟩

/-- the relation is invariant under a change of witnessed parameters. -/
theorem DataRel.move {mode} (h : DataRel S (meaningOf S) f F p mode)
    (d : Presentation S f F) (params : SpineAt S (bound F.params) blank p p q) :
    MoveAt S f F p q mode := by
  induction h with
  | blocked l r => intro _ _ _ _; exact .blocked l r
  | @value j ix a b c C M p₁ a₁ p₂ a₂ member ctor ea eb ra rb fields one two ih =>
    intro N iy mem indices
    rw [member] at mem
    cases mem
    have m := List.mem_of_getElem? member
    have t := List.mem_of_getElem? ctor
    have eq := d.dataEqual member params indices
    have flipped := DataRel.flip (d.lawful params.self) fields
      ⟨M, m, C, t, [], rfl, _, _, .nil⟩
    exact .value member ctor (params.before d.check.params .empty ea)
      (params.before d.check.params .empty eb) (ra.convert eq) (rb.convert eq)
      (ih [] _ _ ⟨M, m, C, t, rfl⟩ (d.locals params))
      (d.square params member one (d.results params member t fields) indices)
      (d.square params member two (d.results params member t flipped) indices)
  | done => intro _ _ _ _ _; exact .done
  | ordinary e _ ih =>
    intro before l' r' inside loc
    have next := inside.next
    obtain ⟨_, m, _, c, shape⟩ := inside
    exact .ordinary (loc.env.change (d.types _ _ (.ordinary m c shape)).2 e) (ih _ _ _ next (loc.ordinary d m c shape e))
  | @recursive k ds j ix rest l r x y s s' _ typed _ child tail =>
    intro before l' r' inside loc
    have next := inside.next
    obtain ⟨_, m, _, c, shape⟩ := inside
    have change := d.childEqual m c shape loc.env loc.left loc.right
    refine .recursive ?_ (typed.convert change) (tail _ _ _ next loc.recursive)
    intro z z' b b' dom
    obtain ⟨u, v, old, full⟩ := loc.domains d (covered_domains m c shape) dom r
    obtain ⟨N, mem⟩ := d.target m c shape
    exact child _ _ _ _ old mem (d.indices (.child m c shape mem) full.env full.left)

end LambdaP.Full.Open
