/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.ChangeBase

/-!
# parameters under local fields and domains
-/

namespace LambdaP.Full

/-- related parameters under a local telescope. -/
structure Locals (S : Signature) (R : Runtime) (F : Family) (p p' : Tm)
    (Δ : Ctx) (σ τ : Sub) : Prop where
  env : Env S R (Δ.reverse ++ F.params.reverse) σ τ
  left : Above F p Δ σ
  right : Above F p' Δ τ

variable {S : Signature} {R : Runtime} {F : Family} {f j : Nat} {M : Member}
  {p q x y ix iy : Tm} {Δ Γ : Ctx} {σ τ : Sub} {before after : List Arg}

/-- start at the two related parameter spines. -/
theorem Presentation.locals (d : Presentation S R f F)
    (params : SpineAt S R (bound F.params) blank p p q) :
    Locals S R F p q [] (p.spineSub blank) (q.spineSub blank) :=
  ⟨d.environment params, Parameters.above params.self,
    Parameters.above (params.reverse d.params .nil).self⟩

/-- moving a local context back to the first parameter spine. -/
theorem Locals.symm (h : Locals S R F p q Δ σ τ) : Locals S R F q p Δ τ σ :=
  ⟨h.env.symm, h.right, h.left⟩

/-- keep the next local variable unchanged. -/
theorem Locals.keep {t} (h : Locals S R F p q Δ σ τ) (d : Presentation S R f F)
    (decl : Declared F Δ t) (e : El S (meaningOf S R (t.subst σ)) (t.subst σ) x y) :
    Locals S R F p q (Δ ++ [t]) (Sub.cons x σ) (Sub.cons x τ) := by
  refine ⟨?_, h.left.cons _ _, h.right.cons _ _⟩
  rw [List.reverse_append, List.append_assoc]
  exact h.env.same (d.types _ _ decl).1 (d.types _ _ decl).2 e

/-- interpret the remaining part of a covered telescope. -/
theorem Presentation.suffix (d : Presentation S R f F) (cover : CoveredAfter F Δ Γ) :
    Telescope S R (Δ.reverse ++ F.params.reverse) Γ := by
  intro before A after e
  have h := d.types _ _ (cover before A after e)
  rw [List.reverse_append, List.append_assoc] at h
  exact ⟨_, h⟩

/-- move a domain tuple from the new parameters back to the original ones. -/
theorem Locals.domains {b l r z z'} (h : Locals S R F p q Δ σ τ)
    (d : Presentation S R f F) (cover : CoveredAfter F Δ Γ)
    (w : Tele S (meaningOf S R) Γ τ b z z' l r) (old : Sub) :
    ∃ l' r', Tele S (meaningOf S R) Γ σ old z z' l' r' ∧
      Locals S R F p q (Δ ++ Γ) l' l := by
  obtain ⟨l', r', w', env⟩ := w.change (d.suffix cover) h.env.symm old
  refine ⟨l', r', w', ?_, h.left.tele w', h.right.tele w⟩
  rw [List.reverse_append, List.append_assoc]
  exact env.symm

/-- an index spine in the model can be read at the first parameter instance. -/
theorem Presentation.spine (d : Presentation S R f F)
    (params : Parameters S R F p) (mem : F.members[j]? = some M)
    (s : Spines S (meaningOf S R) M.indices (p.spineSub blank) ix iy) :
    SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy := by
  obtain ⟨_, _, w⟩ := s
  exact w.spineAt (d.telescope (covered_indices mem)) (d.environment params)

/-- related result indices compose across a change of parameters. -/
theorem Presentation.square {a b} (d : Presentation S R f F)
    (params : SpineAt S R (bound F.params) blank p p q) (mem : F.members[j]? = some M)
    (h : Spines S (meaningOf S R) M.indices (p.spineSub blank) a ix)
    (left : SpineAt S R (bound M.indices) (p.spineSub blank) a a b)
    (right : SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy) :
    Spines S (meaningOf S R) M.indices (q.spineSub blank) b iy := by
  have co := d.coherent params.self
  have cov := covered_indices mem
  have one : Spines S (meaningOf S R) M.indices (p.spineSub blank) a b := ⟨_, _, left.tele _⟩
  have two : Spines S (meaningOf S R) M.indices (p.spineSub blank) ix iy := ⟨_, _, right.tele _⟩
  have both := ((one.flip co cov).chain co cov h).chain co cov two
  have top := d.spine params.self mem both
  exact ⟨_, _, (top.change (d.telescope cov) (d.environment params)).tele _⟩

/-- the ordinary entries in related fields extend a change of parameters
through the entire field list. -/
theorem DataRel.finish {a b r} (d : Presentation S R f F)
    (inside : Inside F before after)
    (loc : Locals S R F p q (before.filterMap Arg.ordinary?) σ τ)
    (h : DataRel S (meaningOf S R) f F p (.fields after σ r a b)) :
    Locals S R F p q ((before ++ after).filterMap Arg.ordinary?)
      (fieldSub (entries f F.params.length (ordinals before) after) a σ)
      (fieldSub (entries f F.params.length (ordinals before) after) a τ) := by
  induction after generalizing before a b σ r τ with
  | nil => cases h; rw [List.append_nil]; exact loc
  | cons arg rest ih =>
    have next := inside.next
    obtain ⟨M, m, C, c, shape⟩ := inside
    rw [show before ++ arg :: rest = (before ++ [arg]) ++ rest by simp]
    cases h with
    | @ordinary k t _ _ _ x _ _ _ e tail =>
      have move := loc.keep d (.ordinary m c shape) e
      have l : Locals S R F p q ((before ++ [Arg.ordinary k t]).filterMap Arg.ordinary?)
          (Sub.cons x σ) (Sub.cons x τ) := by
        rw [List.filterMap_append]; exact move
      have out := ih next l tail
      simp [ordinals, Arg.ordinary?, entries, Arg.isOrdinary, fieldSub] at out ⊢
      exact out
    | @recursive k ds j ix _ _ _ _ _ _ _ _ _ tail =>
      have l : Locals S R F p q ((before ++ [Arg.recursive k ds j ix]).filterMap Arg.ordinary?) σ τ :=
        by simpa [List.filterMap_cons, Arg.ordinary?] using loc
      have out := ih next l tail
      simp [ordinals, List.filterMap_cons, Arg.ordinary?, entries, Arg.isOrdinary, fieldSub] at out ⊢
      exact out

/-- changing parameters preserves the result index condition of one node. -/
theorem Presentation.results {C : Ctor} {a b} (d : Presentation S R f F)
    (params : SpineAt S R (bound F.params) blank p p q) (mem : F.members[j]? = some M)
    (ctor : C ∈ M.ctors)
    (h : DataRel S (meaningOf S R) f F p
      (.fields C.args (p.spineSub blank) (p.spineSub blank) a b)) :
    SpineAt S R (bound M.indices) (p.spineSub blank)
      (resultIndices f F C p a) (resultIndices f F C p a) (resultIndices f F C q a) := by
  have m := List.mem_of_getElem? mem
  have loc := DataRel.finish (before := []) d ⟨M, m, C, ctor, rfl⟩ (d.locals params) h
  exact d.indices (.result m ctor) loc.env loc.left

end LambdaP.Full
