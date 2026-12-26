/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Assignment

/-!
# the interpretation theorem

inert declarations are a finite sequence of fresh constants, each with a type which may mention the
earlier ones, and with no equation. an opaque constant and an axiom are both of this form. an
interpretation gives to each declaration in turn a closed term of the translated type. the theorem
says that the translation of a derivation is a derivation over the base.

the sequences are written with the latest declaration first, like the contexts of Lean4Lean.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-! ## translations between environments -/

/-- a translation of a large environment into a small one. each constant keeps its name at the
translated type, or has a term of the translated type. each equation holds after translation. -/
structure Translation (large small : VEnv) (s : Assignment) : Prop where
  /-- the assigned terms are closed. -/
  closing : Closing s
  /-- each constant is kept or replaced, at its translated type. -/
  constants : ∀ {c ci}, large.constants c = some ci →
    (s c = none ∧ small.constants c = some ⟨ci.uvars, interp s ci.type⟩) ∨
    ∃ t, s c = some t ∧ small.HasType ci.uvars [] t (interp s ci.type)
  /-- each equation holds after translation. -/
  defeqs : ∀ {df}, large.defeqs df →
    small.IsDefEq df.uvars [] (interp s df.lhs) (interp s df.rhs) (interp s df.type)

/-- a translation keeps typing and definitional equality, by one induction on the derivation. the
case of a replaced constant uses the congruence of its term in the universe levels. -/
theorem Translation.isDefEq {large small : VEnv} {s : Assignment} (T : Translation large small s)
    (ord : small.Ordered) {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (H : large.IsDefEq U Γ e1 e2 A) :
    small.IsDefEq U (Γ.map (interp s)) (interp s e1) (interp s e2) (interp s A) := by
  induction H with
  | bvar h => exact .bvar (lookup_interp T.closing h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF found wf wf' len eq =>
    rw [interp_instL]
    rcases T.constants found with ⟨keep, here⟩ | ⟨t, keep, typed⟩
    · rw [interp_none keep, interp_none keep]
      exact .constDF here wf wf' len eq
    · rw [interp_some keep, interp_some keep]
      exact (IsDefEq.instL_r ord (Γ := []) trivial wf wf' eq typed).weak0 ord
  | appDF _ _ ih1 ih2 => rw [interp_inst T.closing]; exact .appDF ih1 ih2
  | lamDF _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeqDF _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ ih1 ih2 =>
    rw [interp_inst T.closing, interp_inst T.closing]
    exact .beta ih1 ih2
  | eta _ ih =>
    simp only [interp]
    rw [VExpr.lift, interp_liftN T.closing]
    exact .eta ih
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra found wf len =>
    rw [interp_instL, interp_instL, interp_instL]
    exact (IsDefEq.instL (Γ := []) wf (T.defeqs found)).weak0 ord

/-- a translation keeps the types over a context. -/
theorem Translation.isType {large small : VEnv} {s : Assignment} (T : Translation large small s)
    (ord : small.Ordered) {U : Nat} {Γ : List VExpr} {A : VExpr} (H : large.IsType U Γ A) :
    small.IsType U (Γ.map (interp s)) (interp s A) :=
  have ⟨u, h⟩ := H
  have out := T.isDefEq ord h
  ⟨u, out⟩

/-- a translation keeps well-formed contexts. -/
theorem Translation.context {large small : VEnv} {s : Assignment} (T : Translation large small s)
    (ord : small.Ordered) {U : Nat} :
    ∀ {Γ : List VExpr}, OnCtx Γ (large.IsType U) → OnCtx (Γ.map (interp s)) (small.IsType U)
  | [], _ => trivial
  | _ :: _, ⟨rest, type⟩ => ⟨T.context ord rest, T.isType ord type⟩

/-! ## inert declarations -/

/-- the environment after a sequence of inert declarations, the latest first. each has a fresh name
and a type which is well formed over the declarations before it. -/
inductive Extends (E : VEnv) : List VConstVal → VEnv → Prop
  | nil : Extends E [] E
  | cons {Δ : List VConstVal} {B B' : VEnv} {c : VConstVal} :
    Extends E Δ B → c.toVConstant.WF B → B.addConst c.name c.toVConstant = some B' →
    Extends E (c :: Δ) B'

/-- an interpretation gives to each declaration in turn a closed term of the base, with the universe
parameters of the declaration free, at the type translated by the terms before it. -/
inductive Interpretation (E : VEnv) : List VConstVal → Assignment → Prop
  | nil : Interpretation E [] .empty
  | cons {Δ : List VConstVal} {s : Assignment} {c : VConstVal} {t : VExpr} :
    Interpretation E Δ s → E.HasType c.uvars [] t (interp s c.type) →
    Interpretation E (c :: Δ) (s.set c.name t)

/-- an opaque constant is an inert declaration: the term which Lean asks for shows that the type is
well formed, and is then forgotten. an axiom satisfies the premises of the second rule directly. -/
theorem Extends.opaque {E B B' : VEnv} {Δ : List VConstVal} {c : VConstVal} {value : VExpr}
    (ext : Extends E Δ B) (base : E.Ordered) (typed : B.HasType c.uvars [] value c.type)
    (add : B.addConst c.name c.toVConstant = some B') : Extends E (c :: Δ) B' :=
  have ordered : B.Ordered := by
    clear typed add
    induction ext with
    | nil => exact base
    | cons _ wf add ih => exact .const ih wf add
  .cons ext (typed.isType ordered trivial) add

/-- a declaration has a fresh name, and changes only the constant of this name. -/
theorem addConst_inv {B B' : VEnv} {n : Name} {ci : VConstant} (h : B.addConst n ci = some B') :
    B.constants n = none ∧ B'.defeqs = B.defeqs ∧
      ∀ m, B'.constants m = if n = m then some ci else B.constants m := by
  unfold addConst at h
  split at h <;> cases h
  exact ⟨‹_›, rfl, fun _ => rfl⟩

/-- the base is a part of the extension. -/
theorem Extends.le {E B : VEnv} {Δ : List VConstVal} (h : Extends E Δ B) : E ≤ B := by
  induction h with
  | nil => exact .rfl
  | cons _ _ add ih => exact ih.trans (addConst_le add)

/-- the extension of a well-formed base is well formed. -/
theorem Extends.ordered {E B : VEnv} {Δ : List VConstVal} (h : Extends E Δ B) (base : E.Ordered) :
    B.Ordered := by
  induction h with
  | nil => exact base
  | cons _ wf add ih => exact .const ih wf add

/-- inert declarations add no equation. -/
theorem Extends.defeqs {E B : VEnv} {Δ : List VConstVal} (h : Extends E Δ B) :
    B.defeqs = E.defeqs := by
  induction h with
  | nil => rfl
  | cons _ _ add ih => rw [(addConst_inv add).2.1, ih]

/-- the terms of an interpretation are closed. -/
theorem Interpretation.closing {E : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (base : E.Ordered) : Closing s := by
  induction h with
  | nil => intro _ _ h; cases h
  | @cons Δ s c t _ typed ih =>
    intro n u found
    by_cases same : n = c.name
    · subst same
      rw [s.set_same] at found
      cases found
      exact typed.closedN base trivial
    · rw [s.set_other t same] at found
      exact ih n u found

/-- an interpretation assigns nothing to a constant of the base. -/
theorem Interpretation.keep {E B : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (ext : Extends E Δ B) {n : Name} {ci : VConstant}
    (found : E.constants n = some ci) : s n = none := by
  induction h generalizing B with
  | nil => rfl
  | @cons Δ s c t _ _ ih =>
    cases ext with
    | cons ext _ add =>
      rw [s.set_other t, ih ext]
      rintro rfl
      have := ext.le.constants found
      simp [(addConst_inv add).1] at this

/-- an expression over the base is not changed by an interpretation. -/
theorem Interpretation.same {E B : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (ext : Extends E Δ B) {e : VExpr} (known : Known E e) :
    interp s e = e :=
  interp_same (fun found => h.keep ext found) known

/-- an interpretation is a translation of the extension into the base. -/
theorem Interpretation.translation {E B : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (ext : Extends E Δ B) (base : E.Ordered) : Translation B E s where
  closing := h.closing base
  constants := by
    intro n ci found
    induction h generalizing B with
    | nil =>
      cases ext
      exact .inl ⟨rfl, by rw [interp_empty]; exact found⟩
    | @cons Δ s c t _ typed ih =>
      cases ext with
      | @cons _ B _ _ ext wf add =>
        obtain ⟨new, _, added⟩ := addConst_inv add
        have known := ordered_known (ext.ordered base)
        rw [added] at found
        split at found
        · next same =>
          subst same
          cases found
          refine .inr ⟨t, s.set_same .., ?_⟩
          rwa [interp_set new (known_closed (ext.ordered base) wf.choose_spec).1]
        · next other =>
          rw [s.set_other t (Ne.symm other), interp_set new (known.1 found).choose_spec.1]
          exact ih ext found
  defeqs := by
    intro df found
    rw [ext.defeqs] at found
    have known := (ordered_known base).2 found
    rw [h.same ext known.1.1, h.same ext known.2.1, h.same ext known.1.2]
    exact .extra0 found (base.defEqWF found)

/-- **theorem 1 of the paper (interpretation)**. let `s` be an interpretation of the inert
declarations `Δ` in the base `E`. a context which is well formed over the extension has a
translation which is well formed over the base, and the translation keeps typing and definitional
equality. the judgement of Lean4Lean does not say that its context is well formed, so this is a
hypothesis, used by the first conclusion only. -/
theorem interpretation {E B : VEnv} {Δ : List VConstVal} {s : Assignment} (base : E.Ordered)
    (ext : Extends E Δ B) (h : Interpretation E Δ s) {U : Nat} {Γ : List VExpr}
    (context : OnCtx Γ (B.IsType U)) :
    OnCtx (Γ.map (interp s)) (E.IsType U) ∧
    (∀ {t A}, B.HasType U Γ t A →
      E.HasType U (Γ.map (interp s)) (interp s t) (interp s A)) ∧
    (∀ {t t' A}, B.IsDefEq U Γ t t' A →
      E.IsDefEq U (Γ.map (interp s)) (interp s t) (interp s t') (interp s A)) :=
  have T := h.translation ext base
  ⟨T.context base context, T.isDefEq base, T.isDefEq base⟩

/-! ## conservativity -/

/-- every proposition of the base with a closed proof in the extension has one in the base. the
proposition and the proofs may have the given number of universe parameters. -/
def Conservative (E B : VEnv) (U : Nat) : Prop :=
  ∀ P, E.HasType U [] P (.sort .zero) → (∃ p, B.HasType U [] p P) → ∃ q, E.HasType U [] q P

/-- a type of the base, in any universe, with a closed term in the extension has one in the base. -/
theorem Interpretation.inhabited {E B : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (ext : Extends E Δ B) (base : E.Ordered) {U : Nat} {A p : VExpr}
    (type : E.IsType U [] A) (proof : B.HasType U [] p A) : E.HasType U [] (interp s p) A := by
  have out := (h.translation ext base).isDefEq base proof
  rwa [h.same ext (known_closed base type.choose_spec).1] at out

/-- **conservativity** of inert declarations with an interpretation. -/
theorem Interpretation.conservative {E B : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (ext : Extends E Δ B) (base : E.Ordered) (U : Nat) :
    Conservative E B U :=
  fun _ type proof => ⟨_, h.inhabited ext base ⟨_, type⟩ proof.choose_spec⟩

end LeanTheory
