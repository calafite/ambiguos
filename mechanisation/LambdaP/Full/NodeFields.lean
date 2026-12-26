/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.FamilyForm

/-!
# from witnessed arguments to a family node
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j : Nat} {M : Member} {C : Ctor}
  {p a b c t u v : Tm} {before rest : List Arg} {σ τ : Sub}

/-- repeated applications of related functions at a marked telescope. -/
theorem Related.apps {ds : List (Bool × Tm)}
    (fn : Related S R ((pis ds t).subst σ) u v)
    (args : SpineAt S R (bound (ds.map Prod.snd)) σ a a b) :
    Related S R (t.subst (a.spineSub σ))
      (LambdaP.Full.apps u (ds.map Prod.fst) a) (LambdaP.Full.apps v (ds.map Prod.fst) b) := by
  induction ds generalizing σ u v a b with
  | nil => cases args; exact fn
  | cons pair ds ih =>
    obtain ⟨k, A⟩ := pair
    cases args with
    | cons x y tail =>
      have h := Related.app (k := k) (A := A.subst σ) (B := (pis ds t).subst σ.up) fn x y
      rw [Tm.subst_up_inst] at h
      have out := ih h tail
      exact out

/-- a closing substitution tracking both ordinary field spines. -/
theorem Locals.extend {x y A} (h : Locals S R F p p (before.filterMap Arg.ordinary?) σ τ)
    (d : Presentation S R f F) (mem : M ∈ F.members) (ctor : C ∈ M.ctors) {k}
    (shape : C.args = before ++ .ordinary k A :: rest)
    (e : Related S R (A.subst σ) x y) :
    Locals S R F p p ((before ++ [Arg.ordinary k A]).filterMap Arg.ordinary?)
      (Sub.cons x σ) (Sub.cons y τ) := by
  obtain ⟨ty, sem⟩ := d.types _ _ (.ordinary mem ctor shape)
  rw [List.filterMap_append]
  refine ⟨?_, h.left.cons _ _, h.right.cons _ _⟩
  rw [List.reverse_append, List.append_assoc]
  exact h.env.push ⟨_, ty⟩ (sem h.env.left h.env) e

/-- at every domain tuple the recursive argument gives a related child. -/
theorem Presentation.subtree {k ds ix l r z z'} (d : Presentation S R f F)
    (params : Parameters S R F p) (mem : M ∈ F.members) (ctor : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k ds j ix :: rest)
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) σ τ)
    (fn : Related S R
      (((Arg.recursive k ds j ix).type f F.params.length (ordinals before)).subst σ) u v)
    (w : Tele S (meaningOf S R) (ds.map Prod.snd) σ τ z z' l r) :
    DataRel S (meaningOf S R) f F p
      (.value j (ix.subst l) (apps u (ds.map Prod.fst) z) (apps v (ds.map Prod.fst) z')) := by
  have ts := d.suffix (covered_domains mem ctor shape)
  have env := w.env ts loc.env
  rw [← List.append_assoc, ← List.reverse_append] at env
  have top := loc.left.tele w
  obtain ⟨N, mj⟩ := d.target mem ctor shape
  have inds := d.indices (.child mem ctor shape mj) env top
  have applied := Related.apps (ds := ds)
    (t := .data f j (varSpine F.params.length (ordinals before + ds.length)) ix)
    fn (w.spineAt ts loc.env.left)
  unfold Above at top
  rw [List.length_append, List.length_map] at top
  rw [← w.extends_.1, Tm.subst, ordinals, top] at applied
  exact (applied.atMeaning (d.meaning mj params inds.self)).2.2.2

/-- the field relation and the final pair of substitutions are built together. -/
theorem Presentation.fields (d : Presentation S R f F) (params : Parameters S R F p)
    (inside : Inside F before rest)
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) σ τ)
    (args : SpineAt S R (entries f F.params.length (ordinals before) rest) σ a b c) :
    DataRel S (meaningOf S R) f F p (.fields rest σ τ a c) ∧
    Locals S R F p p ((before ++ rest).filterMap Arg.ordinary?)
      (fieldSub (entries f F.params.length (ordinals before) rest) a σ)
      (fieldSub (entries f F.params.length (ordinals before) rest) c τ) := by
  induction rest generalizing before a b c σ τ with
  | nil =>
    cases args
    rw [List.append_nil]
    exact ⟨.done, loc⟩
  | cons arg rest ih =>
    have next := inside.next
    obtain ⟨M, mem, C, ctor, shape⟩ := inside
    rw [show before ++ arg :: rest = (before ++ [arg]) ++ rest by simp]
    cases args with
    | @cons _ _ _ x y z a₁ b₁ c₁ _ pair tail =>
      cases arg with
      | ordinary k A =>
        have move := loc.extend d mem ctor shape pair
        have tail' := ih (a := a₁) (b := b₁) (c := c₁) next move
        simp [ordinals, Arg.ordinary?, entries, Arg.isOrdinary, fieldSub] at tail' tail ⊢
        obtain ⟨rel, env⟩ := tail' tail
        exact ⟨.ordinary pair.chosen rel, env⟩
      | recursive k ds j ix =>
        have arg : Related S R
            (((Arg.recursive k ds j ix).type f F.params.length (ordinals before)).subst σ) x z :=
          pair
        have typed := arg.checked
        rw [show ordinals before = (before.filterMap Arg.ordinary?).length from rfl,
          loc.left.child] at typed
        have tail' := ih (a := a₁) (b := b₁) (c := c₁) next loc.recursive
        simp [ordinals, List.filterMap_cons, Arg.ordinary?, entries, Arg.isOrdinary, fieldSub]
          at tail' tail ⊢
        obtain ⟨rel, env⟩ := tail' tail
        exact ⟨.recursive (fun _ _ _ _ w => d.subtree params mem ctor shape loc arg w)
          ⟨typed.left, typed.right, typed.equal, trivial⟩ rel, env⟩

end LambdaP.Full
