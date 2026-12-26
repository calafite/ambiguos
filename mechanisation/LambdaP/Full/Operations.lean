/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Literals

/-!
# interpreting declarations in an ambient signature

the induction on derivations uses the semantic operations already supplied
by the declaration prefix. adding a definition requires no new operation.
-/

namespace LambdaP.Full

/-- the semantic operations for a mutual declaration, including congruence. -/
structure Family.Model (S : Signature) (R : Runtime) (f : Nat) (F : Family) : Prop where
  form : ∀ {Γ j M p p' ix ix'}, F.members[j]? = some M →
    Judg S Γ (.equal (.data f j p ix) (.data f j p' ix') (.sort F.level)) →
    LinkedFields S R Γ (bound F.params) blank p p' →
    LinkedFields S R Γ (bound M.indices) (p.spineSub blank) ix ix' →
    Linked S R Γ (.sort F.level) (.data f j p ix) (.data f j p' ix')
  node : ∀ {Γ j M c C p p' a a'}, F.members[j]? = some M → M.ctors[c]? = some C →
    Judg S Γ (.equal (.con f j c p a) (.con f j c p' a')
      (.data f j p (resultIndices f F C p a))) →
    LinkedFields S R Γ (bound F.params) blank p p' →
    LinkedFields S R Γ (entries f F.params.length 0 C.args) (p.spineSub blank) a a' →
    Linked S R Γ (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con f j c p' a')
  eliminate : ∀ {Γ j M p p' ms ms' hs hs' ix ix' s s' l motive},
    F.members[j]? = some M → ms.get j = some motive →
    Judg S Γ (.equal (.elim f j p ms hs ix s) (.elim f j p' ms' hs' ix' s')
      (.app true (apps motive [] ix) s)) →
    LinkedFields S R Γ (bound F.params) blank p p' →
    LinkedFields S R Γ (motiveTele f F l 0 F.members) (p.spineSub blank) ms ms' →
    LinkedFields S R Γ (methodTele f F) (ms.spineSub (p.spineSub blank)) hs hs' →
    LinkedFields S R Γ (bound M.indices) (p.spineSub blank) ix ix' →
    Linked S R Γ (.data f j p ix) s s' →
    Linked S R Γ (.app true (apps motive [] ix) s) (.elim f j p ms hs ix s)
      (.elim f j p' ms' hs' ix' s')

/-- an atomic table respects related arguments at its dependent result. -/
def Primitive.Model (S : Signature) (R : Runtime) (o : Nat) (p : Primitive) : Prop :=
  ∀ {a b c}, SpineAt S R (bound p.args) blank a b c →
    CheckedPair S (p.result.instSpine a) (.prim o b) (.prim o c) →
    Related S R (p.result.instSpine a) (.prim o b) (.prim o c)

/-- operations for the declarations already available in a prefix. -/
structure Operations (U S : Signature) (R : Runtime) : Prop where
  family : ∀ {f F}, U.families f = some F → Family.Model S R f F
  primitive : ∀ {o p}, U.primitives o = some p → Primitive.Model S R o p

variable {S U : Signature} {R : Runtime} {Γ : Ctx} {o : Nat} {p : Primitive} {a b out : Tm}

/-- interpret open calls by applying the closed operation at each instance. -/
theorem Primitive.Model.openCall (h : p.Model S R o) (sig : Ordered S) (shape : a.IsSpine)
    (eq : Judg S Γ (.equal (.prim o a) (.prim o b) (p.result.instSpine a)))
    (args : LinkedFields S R Γ (bound p.args) blank a b) :
    Linked S R Γ (p.result.instSpine a) (.prim o a) (.prim o b) := by
  intro ρ σ τ l r
  have pair := eq.instances sig l r
  rw [instSpine_subst _ _ _ shape] at pair ⊢
  exact h (args l r) pair

/-- a term with a tree key evaluates deeply to itself. -/
theorem Tm.deep_of_key {key} (h : a.skeleton = some key) : Red S .deep a a := by
  induction a generalizing key <;> simp [Tm.skeleton] at h
  case lit => exact .deepLit
  case nil => exact .deepNil
  case con ihp iha =>
    obtain ⟨_, e, _⟩ := h
    exact .deepCon (iha e)
  case cons ih it =>
    rename_i x y
    cases he : x.skeleton <;> cases te : y.skeleton <;> simp [he, te] at h
    exact .deepCons (ih he) (it te)

/-- the kernel equation is a step at every instance, including new spellings. -/
theorem Primitive.step (found : S.primitives o = some p) (entry : p.lookup a = some out)
    (ca : a.Scoped 0) (cb : out.Scoped 0) (σ : Sub) :
    Red S .step ((Tm.prim o a).subst σ) (out.subst σ) := by
  simp only [Tm.subst, closed_subst ca, closed_subst cb]
  refine .prim found ?_ entry
  cases e : a.skeleton with
  | none => simp [Primitive.lookup, e] at entry
  | some _ => exact Tm.deep_of_key e

/-- literal formation under any substitution. -/
theorem Linked.litTy : Linked S R Γ (.sort 0) .litTy .litTy := by
  intro _ _ _ _ _
  exact CheckedPair.types ⟨.litTy, .litTy, .reflexive .litTy⟩ (lit_meaning _ _) (lit_meaning _ _)

/-- the universe hierarchy under any substitution. -/
theorem Linked.sort {i} : Linked S R Γ (.sort (i + 1)) (.sort i) (.sort i) := by
  intro _ _ _ _ _
  exact CheckedPair.types ⟨.sort, .sort, .reflexive .sort⟩ (sort_meaning _ _ _) (sort_meaning _ _ _)

/-- empty type formation under any substitution. -/
theorem Linked.void : Linked S R Γ (.sort 0) .void .void := by
  intro _ _ _ _ _
  exact CheckedPair.types (T := voidSem) ⟨.void, .void, .reflexive .void⟩
    (.void (.refl .void)) (.void (.refl .void))

/-- literals supply their own witnesses. -/
theorem Linked.lit {n} : Linked S R Γ .litTy (.lit n) (.lit n) := by
  intro _ _ _ _ _
  exact ⟨0, _, lit_meaning _ _, .lit, .lit, .reflexive .lit, ⟨n, .refl .lit, .refl .lit⟩⟩

end LambdaP.Full
