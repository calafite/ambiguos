/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Typing.Strong

/-!
# replacing constants by closed terms

an assignment gives a term to some names. the translation of an expression replaces each assigned
constant by the instance of its term at the same universe levels. this file proves that the
translation commutes with lifting, with substitution and with the instantiation of levels, and that
it changes nothing in an expression over constants which are not assigned.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- a term for some constants. -/
abbrev Assignment := Name → Option VExpr

/-- the assignment which changes no constant. -/
def Assignment.empty : Assignment := fun _ => none

/-- gives a term to one more constant. -/
def Assignment.set (s : Assignment) (c : Name) (t : VExpr) : Assignment :=
  fun n => if n = c then some t else s n

/-- the new constant has the new term. -/
theorem Assignment.set_same (s : Assignment) (c : Name) (t : VExpr) : s.set c t c = some t := by
  simp [Assignment.set]

/-- every other constant keeps what it had. -/
theorem Assignment.set_other (s : Assignment) {c n : Name} (t : VExpr) (h : n ≠ c) :
    s.set c t n = s n := by
  simp [Assignment.set, h]

/-- the translation of an expression: each assigned constant becomes the instance of its term at the
same levels. -/
def interp (s : Assignment) : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c ls => match s c with
    | some t => t.instL ls
    | none => .const c ls
  | .app f a => .app (interp s f) (interp s a)
  | .lam A b => .lam (interp s A) (interp s b)
  | .forallE A b => .forallE (interp s A) (interp s b)

/-- every assigned term is closed. -/
def Closing (s : Assignment) : Prop := ∀ c t, s c = some t → t.ClosedN

/-- the translation of an assigned constant. -/
theorem interp_some {s : Assignment} {c : Name} {t : VExpr} (h : s c = some t) (ls : List VLevel) :
    interp s (.const c ls) = t.instL ls := by
  simp only [interp, h]

/-- the translation of a constant which is not assigned. -/
theorem interp_none {s : Assignment} {c : Name} (h : s c = none) (ls : List VLevel) :
    interp s (.const c ls) = .const c ls := by
  simp only [interp, h]

/-- the translation commutes with lifting. -/
theorem interp_liftN {s : Assignment} (closing : Closing s) (n : Nat) (e : VExpr) (k : Nat) :
    interp s (VExpr.liftN n e k) = VExpr.liftN n (interp s e) k := by
  induction e generalizing k with
  | const c ls =>
    simp only [VExpr.liftN, interp]
    cases h : s c with
    | none => rfl
    | some t => exact ((closing c t h).instL.liftN_eq (Nat.zero_le _)).symm
  | _ => simp_all [VExpr.liftN, interp]

/-- the translation commutes with the instantiation of universe levels. -/
theorem interp_instL (s : Assignment) (ls : List VLevel) (e : VExpr) :
    interp s (e.instL ls) = (interp s e).instL ls := by
  induction e with
  | const c us =>
    simp only [VExpr.instL, interp]
    cases s c with
    | none => rfl
    | some t => exact VExpr.instL_instL.symm
  | _ => simp_all [VExpr.instL, interp]

/-- the translation commutes with the substitution of one variable. -/
theorem interp_inst {s : Assignment} (closing : Closing s) (e a : VExpr) (k : Nat) :
    interp s (e.inst a k) = (interp s e).inst (interp s a) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [VExpr.inst, interp, VExpr.instVar]
    split
    · rfl
    · split
      · exact interp_liftN closing ..
      · rfl
  | const c ls =>
    simp only [VExpr.inst, interp]
    cases h : s c with
    | none => rfl
    | some t => exact ((closing c t h).instL.instN_eq (Nat.zero_le _)).symm
  | _ => simp_all [VExpr.inst, interp]

/-- the translation of a closed expression is closed. -/
theorem interp_closed {s : Assignment} (closing : Closing s) {e : VExpr} {k : Nat}
    (h : e.ClosedN k) : (interp s e).ClosedN k := by
  induction e generalizing k with
  | const c ls =>
    simp only [interp]
    cases found : s c with
    | none => trivial
    | some t => exact (closing c t found).instL.mono (Nat.zero_le _)
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | _ => exact h

/-- the translation of the type of a variable. -/
theorem lookup_interp {s : Assignment} (closing : Closing s) {Γ : List VExpr} {i : Nat} {A : VExpr}
    (h : Lookup Γ i A) : Lookup (Γ.map (interp s)) i (interp s A) := by
  induction h with
  | zero => rw [VExpr.lift, interp_liftN closing]; exact .zero
  | succ _ ih => rw [VExpr.lift, interp_liftN closing]; exact .succ ih

/-! ## the constants of an expression -/

/-- every constant of the expression is declared and has the declared number of levels. -/
def Known (E : VEnv) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const c ls => ∃ ci, E.constants c = some ci ∧ ls.length = ci.uvars
  | .app f a => Known E f ∧ Known E a
  | .lam A b | .forallE A b => Known E A ∧ Known E b

/-- a larger environment knows more expressions. -/
theorem Known.mono {E E' : VEnv} (le : E ≤ E') {e : VExpr} (h : Known E e) : Known E' e := by
  induction e with
  | const c _ => exact h.imp fun _ h => ⟨le.constants h.1, h.2⟩
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | _ => trivial

/-- lifting changes no constant. -/
theorem known_liftN {E : VEnv} (n : Nat) (e : VExpr) (k : Nat) :
    Known E (VExpr.liftN n e k) ↔ Known E e := by
  induction e generalizing k <;> simp_all [VExpr.liftN, Known]

/-- the instantiation of levels keeps each constant and the number of its levels. -/
theorem known_instL {E : VEnv} (ls : List VLevel) (e : VExpr) :
    Known E (e.instL ls) ↔ Known E e := by
  induction e <;> simp_all [VExpr.instL, Known]

/-- substitution adds only the constants of the new term. -/
theorem known_inst {E : VEnv} (e a : VExpr) (k : Nat) (he : Known E e) (ha : Known E a) :
    Known E (e.inst a k) := by
  induction e generalizing k with
  | bvar i =>
    simp only [VExpr.inst, VExpr.instVar]
    split
    · trivial
    · split
      · exact (known_liftN ..).2 ha
      · trivial
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1 _ he.1, ih2 _ he.2⟩
  | _ => exact he

/-- the type of a variable has the constants of its context. -/
theorem known_lookup {E : VEnv} {Γ : List VExpr} {i : Nat} {A : VExpr} (h : Lookup Γ i A)
    (ctx : ∀ B ∈ Γ, Known E B) : Known E A := by
  induction h with
  | zero => exact (known_liftN ..).2 (ctx _ (.head _))
  | succ _ ih => exact (known_liftN ..).2 (ih fun B m => ctx B (.tail _ m))

/-- the constants of a longer context. -/
theorem known_cons {E : VEnv} {Γ : List VExpr} {A : VExpr} (h : Known E A)
    (ctx : ∀ B ∈ Γ, Known E B) : ∀ B ∈ A :: Γ, Known E B
  | _, .head _ => h
  | _, .tail _ m => ctx _ m

/-- typed terms have only declared constants, if this holds for the declarations. -/
theorem known_of {E : VEnv} (types : E.OnTypes fun _ e A => Known E e ∧ Known E A) {U : Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr} (H : E.IsDefEq U Γ e1 e2 A) (ctx : ∀ B ∈ Γ, Known E B) :
    Known E e1 ∧ Known E e2 ∧ Known E A := by
  induction H with
  | bvar h => exact ⟨trivial, trivial, known_lookup h ctx⟩
  | symm _ ih => exact ⟨(ih ctx).2.1, (ih ctx).1, (ih ctx).2.2⟩
  | trans _ _ ih1 ih2 => exact ⟨(ih1 ctx).1, (ih2 ctx).2.1, (ih1 ctx).2.2⟩
  | sortDF => exact ⟨trivial, trivial, trivial⟩
  | constDF h _ _ len eq =>
    obtain ⟨_, known, _⟩ := types.1 h
    exact ⟨⟨_, h, len⟩, ⟨_, h, eq.length_eq ▸ len⟩, (known_instL ..).2 known⟩
  | appDF _ _ ih1 ih2 =>
    have f := ih1 ctx
    have a := ih2 ctx
    exact ⟨⟨f.1, a.1⟩, ⟨f.2.1, a.2.1⟩, known_inst _ _ _ f.2.2.2 a.1⟩
  | lamDF _ _ ih1 ih2 =>
    have a := ih1 ctx
    have b := ih2 (known_cons a.1 ctx)
    exact ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, a.1, b.2.2⟩
  | forallEDF _ _ ih1 ih2 =>
    have a := ih1 ctx
    have b := ih2 (known_cons a.1 ctx)
    exact ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, trivial⟩
  | defeqDF _ _ ih1 ih2 => exact ⟨(ih2 ctx).1, (ih2 ctx).2.1, (ih1 ctx).2.1⟩
  | beta _ _ ih1 ih2 =>
    have a := ih2 ctx
    have b := ih1 (known_cons a.2.2 ctx)
    exact ⟨⟨⟨a.2.2, b.1⟩, a.1⟩, known_inst _ _ _ b.1 a.1, known_inst _ _ _ b.2.2 a.1⟩
  | eta _ ih =>
    have a := ih ctx
    exact ⟨⟨a.2.2.1, (known_liftN ..).2 a.1, trivial⟩, a.1, a.2.2⟩
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact ⟨(ih2 ctx).1, (ih3 ctx).1, (ih1 ctx).1⟩
  | extra h =>
    have a := types.2 h
    exact ⟨(known_instL ..).2 a.1.1, (known_instL ..).2 a.2.1, (known_instL ..).2 a.1.2⟩

/-- the declarations of an ordered environment have only declared constants. -/
theorem ordered_known {E : VEnv} (ord : E.Ordered) :
    E.OnTypes fun _ e A => Known E e ∧ Known E A :=
  ord.induction (fun E _ e A => Known E e ∧ Known E A)
    (fun le h => ⟨h.1.mono le, h.2.mono le⟩)
    fun _ types h => have a := known_of types h (by simp); ⟨a.1, a.2.2⟩

/-- a closed typed term and its type have only declared constants. -/
theorem known_closed {E : VEnv} (ord : E.Ordered) {U : Nat} {e A : VExpr}
    (h : E.HasType U [] e A) : Known E e ∧ Known E A :=
  have a := known_of (ordered_known ord) h (by simp)
  ⟨a.1, a.2.2⟩

/-- two assignments which agree on the declared constants translate an expression over them in the
same way. -/
theorem interp_congr {E : VEnv} {s s' : Assignment}
    (agree : ∀ {c ci}, E.constants c = some ci → s c = s' c) {e : VExpr} (h : Known E e) :
    interp s e = interp s' e := by
  induction e with
  | const c _ => obtain ⟨_, h, _⟩ := h; simp only [interp, agree h]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [interp, ih1 h.1, ih2 h.2]
  | _ => rfl

/-- the empty assignment changes no expression. -/
theorem interp_empty (e : VExpr) : interp .empty e = e := by
  induction e <;> simp_all [interp, Assignment.empty]

/-- an expression over constants which are not assigned is not changed. -/
theorem interp_same {E : VEnv} {s : Assignment}
    (keep : ∀ {c ci}, E.constants c = some ci → s c = none) {e : VExpr} (h : Known E e) :
    interp s e = e :=
  (interp_congr (s' := .empty) keep h).trans (interp_empty e)

/-- a term for a new constant does not change the translation of an older expression. -/
theorem interp_set {E : VEnv} {s : Assignment} {c : Name} {t : VExpr} (new : E.constants c = none)
    {e : VExpr} (h : Known E e) : interp (s.set c t) e = interp s e :=
  interp_congr (fun {n ci} found => s.set_other t (by rintro rfl; simp [new] at found)) h

end LeanTheory
