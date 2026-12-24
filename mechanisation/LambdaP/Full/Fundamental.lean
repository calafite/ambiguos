/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.PrimitiveModel

/-!
# induction in declaration order
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {p : Primitive} {F : Family} {f o g : Nat}
  {A b : Tm} {Γ : Ctx} {J : Form}

/-- every signature extends itself. -/
theorem Extends.refl (S : Signature) : Extends S S := ⟨id, id, id, id⟩

/-- the derivation induction supplies the hypotheses for the next declaration. -/
theorem Operations.interprets (h : Operations U S R) (sig : Ordered S) (ext : Extends U S) :
    Interprets U S R := fun d => d.interpret sig ext h

/-- there are no operations to check in the empty signature. -/
theorem Operations.empty : Operations .empty S R := by
  constructor <;> intro _ _ e <;> cases e

/-- a definition inlines its already interpreted kernel body. -/
theorem Operations.define (h : Operations U S R) : Operations (U.define g A b) S R :=
  ⟨h.family, h.primitive⟩

/-- a higher-order primitive needs nothing besides its definition. -/
theorem Operations.higher {ks : List Bool} (h : Operations U S R) :
    Operations (U.callable g ks) S R := ⟨h.family, h.primitive⟩

/-- extend a prefix by one family model. -/
theorem Operations.addFamily (h : Operations U S R) (m : F.Model S R f) :
    Operations (U.family f F) S R := by
  refine ⟨?_, h.primitive⟩
  intro i I found
  change insertAt _ _ _ _ = _ at found
  unfold insertAt at found
  split at found
  · subst i; cases found; exact m
  · exact h.family found

/-- extend a prefix by one interpreted atomic operation. -/
theorem Operations.addPrimitive (h : Operations U S R) (m : p.Model S R o) :
    Operations (U.operation o p) S R := by
  refine ⟨h.family, ?_⟩
  intro i q found
  change insertAt _ _ _ _ = _ at found
  unfold insertAt at found
  split at found
  · subst i; cases found; exact fun {_ _ _} args pair => m args pair
  · exact fun {_ _ _} args pair => h.primitive found args pair

/-- the two declaration obligations are local to the prefix immediately
before the declaration. the induction interprets the entire prefix there. -/
theorem Ordered.operations (d : Ordered U) (sig : Ordered S) (ext : Extends U S)
    (family : ∀ {V f F}, Ordered V → Extends V S → Interprets V S R →
      S.families f = some F → F.Checked V → F.Model S R f)
    (trees : ∀ {V o p}, Ordered V → Extends V S → Interprets V S R →
      S.primitives o = some p → p.Checked V → p.Reads V S R) :
    Operations U S R := by
  induction d with
  | empty => exact .empty
  | @define V g A b _ fresh _ ih =>
    exact (ih ((Extends.define A b fresh).trans ext)).define
  | higher _ fresh _ _ ih => exact (ih ((Extends.higher _ fresh).trans ext)).higher
  | @family V f F prev fresh check ih =>
    have e := (Extends.family F fresh).trans ext
    have ops := ih e
    have found : S.families f = some F := ext.families (by simp [Signature.family, insertAt])
    exact ops.addFamily (family prev e (ops.interprets sig e) found check)
  | @operation V o p prev fresh check ih =>
    have e := (Extends.operation p fresh).trans ext
    have ops := ih e
    have found : S.primitives o = some p := ext.primitives (by simp [Signature.operation, insertAt])
    have sem : Interprets V S R := ops.interprets sig e
    exact ops.addPrimitive (check.model e sem found (trees prev e sem found check))

/-- a signature whose atomic data are all literals. -/
def NoFamilies (S : Signature) : Prop := ∀ f, S.families f = none

/-- in a prefix without families the first step of every data path is a literal. -/
theorem FirstOrder.literal (h : FirstOrder U Γ A) (none : NoFamilies S) (ext : Extends U S) :
    Judg U Γ (.equal A .litTy (.sort 0)) := by
  rcases h.step with eq | ⟨f, _, _, _, _, _, found, _⟩
  · exact eq
  · have e := ext.families found
    rw [none f] at e
    cases e

/-- the fundamental lemma for signatures without inductive declarations.
the signature can contain dependent atomic tables and transparent definitions. -/
theorem Ordered.literalModel (sig : Ordered S) (none : NoFamilies S) (R : Runtime) :
    Interprets S S R := by
  refine Operations.interprets ?_ sig (.refl S)
  apply sig.operations sig (.refl S)
  · intro V f F _ _ _ found
    rw [none f] at found
    cases found
  · intro V o p _ e sem _ check
    apply check.readLiterals e sem
    intro before t after shape
    rw [List.append_nil]
    exact (check.args before t after shape).2.literal none e

/-- a closed typed term has a witness in every model of its signature. -/
theorem Interprets.term (h : Interprets S S R) (d : Typed S b A) : Related S R A b b :=
  Linked.closed (h d)

/-- typed conversion relates the two closed instances. -/
theorem Interprets.equality {c} (h : Interprets S S R) (d : Equal S b c A) : Related S R A b c :=
  Linked.closed (h d)

/-- consistency follows from interpretation at the empty type. -/
theorem Interprets.consistent (h : Interprets S S R) (d : Typed S b .void) : False :=
  (h.term d).absurd

/-- a closed literal term reduces and converts to a unique literal. -/
theorem Interprets.canonicity (h : Interprets S S R) (d : Typed S b .litTy) :
    ∃ n, Reduces S b (.lit n) .litTy ∧
      ∀ m, Equal S b (.lit m) .litTy → m = n := by
  obtain ⟨n, r, _⟩ := ((h.term d).atMeaning (lit_meaning _ _)).2.2.2
  refine ⟨n, r, ?_⟩
  intro m eq
  obtain ⟨_, l, k⟩ := ((h.equality eq).atMeaning (lit_meaning _ _)).2.2.2
  cases k.fixed trivial
  cases r.unique l trivial trivial
  rfl

end LambdaP.Full
