/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Literals

/-!
# interpreting declarations in an ambient signature

the induction on derivations uses the semantic operations already supplied
by the declaration prefix. adding a definition requires no new operation.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

/-- the semantic operations for a mutual declaration, including congruence. -/
structure FamilyModel (S : Signature) (f : Nat) (F : Family) : Prop where
  form : ∀ {Γ j M p p' ix ix'}, F.members[j]? = some M →
    Judg S Γ (.equal (.data f j p ix) (.data f j p' ix') (.sort F.level)) →
    LinkedFields S Γ (bound F.params) blank p p' →
    LinkedFields S Γ (bound M.indices) (p.spineSub blank) ix ix' →
    Linked S Γ (.sort F.level) (.data f j p ix) (.data f j p' ix')
  node : ∀ {Γ j M c C p p' a a'}, F.members[j]? = some M → M.ctors[c]? = some C →
    Judg S Γ (.equal (.con f j c p a) (.con f j c p' a')
      (.data f j p (resultIndices f F C p a))) →
    LinkedFields S Γ (bound F.params) blank p p' →
    LinkedFields S Γ (entries f F.params.length 0 C.args) (p.spineSub blank) a a' →
    Linked S Γ (.data f j p (resultIndices f F C p a)) (.con f j c p a) (.con f j c p' a')
  eliminate : ∀ {Γ j M p p' ms ms' hs hs' ix ix' s s' l motive},
    F.members[j]? = some M → ms.get j = some motive →
    Judg S Γ (.equal (.elim f j p ms hs ix s) (.elim f j p' ms' hs' ix' s')
      (.app true (apps motive [] ix) s)) →
    LinkedFields S Γ (bound F.params) blank p p' →
    LinkedFields S Γ (motiveTele f F l 0 F.members) (p.spineSub blank) ms ms' →
    LinkedFields S Γ (methodTele f F) (ms.spineSub (p.spineSub blank)) hs hs' →
    LinkedFields S Γ (bound M.indices) (p.spineSub blank) ix ix' →
    Linked S Γ (.data f j p ix) s s' →
    Linked S Γ (.app true (apps motive [] ix) s) (.elim f j p ms hs ix s)
      (.elim f j p' ms' hs' ix' s')

/-- an atomic table respects related arguments at its dependent result. -/
def TableModel (S : Signature) (o : Nat) (p : Primitive) : Prop :=
  ∀ {a b c}, SpineAt S (bound p.args) blank a b c →
    CheckedPair S (p.result.instSpine a) (.prim o b) (.prim o c) →
    Related S (p.result.instSpine a) (.prim o b) (.prim o c)

/-- operations for the declarations already available in a prefix. -/
structure Operations (U S : Signature) : Prop where
  family : ∀ {f F}, U.families f = some F → FamilyModel S f F
  primitive : ∀ {o p}, U.primitives o = some p → TableModel S o p

variable {S U : Signature} {Γ : Ctx} {o : Nat} {p : Primitive} {a b out : Tm}

/-- interpret open calls by applying the closed operation at each instance. -/
theorem TableModel.openCall (h : TableModel S o p) (sig : CheckedTables S) (shape : a.IsSpine)
    (eq : Judg S Γ (.equal (.prim o a) (.prim o b) (p.result.instSpine a)))
    (args : LinkedFields S Γ (bound p.args) blank a b) :
    Linked S Γ (p.result.instSpine a) (.prim o a) (.prim o b) := by
  intro ρ σ τ l r
  have pair := eq.closings sig l r
  rw [instSpine_subst _ _ _ shape] at pair ⊢
  exact h (args l r) pair

/-- literal formation under any substitution. -/
theorem Linked.litTy : Linked S Γ (.sort 0) .litTy .litTy := by
  intro _ _ _ _ _
  exact CheckedPair.types ⟨.litTy, .litTy, .reflexive .litTy⟩ (lit_meaning _) (lit_meaning _)

/-- the elimination of the empty type is blocked. -/
theorem Linked.abort {A A' e e' i} (sig : CheckedTables S)
    (eq : Judg S Γ (.equal (.abort A e) (.abort A' e') A)) (ty : Linked S Γ (.sort i) A A) :
    Linked S Γ A (.abort A e) (.abort A' e') := by
  intro ρ σ τ l r
  obtain ⟨_, m, _⟩ := (ty l.left l.left).decode
  exact (eq.closings sig l r).blocked m (abort_blocked _ _) (abort_blocked _ _)

/-- the universe hierarchy under any substitution. -/
theorem Linked.sort {i} : Linked S Γ (.sort (i + 1)) (.sort i) (.sort i) := by
  intro _ _ _ _ _
  exact CheckedPair.types ⟨.sort, .sort, .reflexive .sort⟩ (sort_meaning _ _) (sort_meaning _ _)

/-- empty type formation under any substitution. -/
theorem Linked.void : Linked S Γ (.sort 0) .void .void := by
  intro _ _ _ _ _
  exact CheckedPair.types (T := (voidSem S)) ⟨.void, .void, .reflexive .void⟩
    (.void (.refl .void)) (.void (.refl .void))

/-- literals supply their own witnesses. -/
theorem Linked.lit {n} : Linked S Γ .litTy (.lit n) (.lit n) := by
  intro _ _ _ _ _
  exact ⟨0, _, lit_meaning _, .lit, .lit, .reflexive .lit, .inr ⟨n, .refl .lit, .refl .lit⟩⟩

end LambdaP.Full.Open
