/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Interpretation

/-!
# replacing one constant by a variable

a derivation over an environment with one more constant, which has no universe parameters, is a
derivation over the smaller environment in a context with one more variable at its outer end. the
constant is replaced by this variable. putting a term for the variable gives the same result as
giving the term to the constant.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-- replaces a constant by the variable with the given number, which grows under binders. the other
variables keep their numbers. -/
def abstract (c : Name) : VExpr → Nat → VExpr
  | .bvar i, _ => .bvar i
  | .sort u, _ => .sort u
  | .const n ls, k => if n = c then .bvar k else .const n ls
  | .app f a, k => .app (abstract c f k) (abstract c a k)
  | .lam A b, k => .lam (abstract c A k) (abstract c b (k + 1))
  | .forallE A b, k => .forallE (abstract c A k) (abstract c b (k + 1))

/-- the context with one more variable at its outer end, of a closed type. -/
def abstractCtx (c : Name) (A : VExpr) : List VExpr → List VExpr
  | [] => [A]
  | B :: Γ => abstract c B Γ.length :: abstractCtx c A Γ

/-- an expression over an environment without the constant is not changed. -/
theorem abstract_fresh {B : VEnv} {c : Name} (new : B.constants c = none) {e : VExpr}
    (known : Known B e) (k : Nat) : abstract c e k = e := by
  induction e generalizing k with
  | const n ls =>
    obtain ⟨_, found, _⟩ := known
    have other : n ≠ c := by rintro rfl; simp [new] at found
    simp [abstract, other]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [abstract, ih1 known.1, ih2 known.2]
  | _ => rfl

/-- the replacement commutes with lifting below the new variable. -/
theorem abstract_liftN (c : Name) (n : Nat) (e : VExpr) {j k : Nat} (le : j ≤ k) :
    abstract c (VExpr.liftN n e j) (n + k) = VExpr.liftN n (abstract c e k) j := by
  induction e generalizing j k with
  | const m ls =>
    simp only [VExpr.liftN, abstract]
    split
    · rw [VExpr.liftN, liftVar_le le]
    · rfl
  | app _ _ ih1 ih2 => simp only [VExpr.liftN, abstract, ih1 le, ih2 le]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [VExpr.liftN, abstract, ih1 le, Nat.add_assoc, ih2 (Nat.succ_le_succ le)]
  | _ => rfl

/-- the replacement commutes with a lift by one. -/
theorem abstract_lift (c : Name) (e : VExpr) (k : Nat) :
    abstract c e.lift (k + 1) = (abstract c e k).lift :=
  Nat.add_comm 1 k ▸ abstract_liftN c 1 e (Nat.zero_le k)

/-- the replacement commutes with the substitution of an inner variable. -/
theorem abstract_instN (c : Name) (e a : VExpr) (j k : Nat) :
    abstract c (e.inst a j) (j + k) = (abstract c e (j + k + 1)).inst (abstract c a k) j := by
  induction e generalizing j with
  | bvar i =>
    simp only [VExpr.inst, abstract, VExpr.instVar]
    split
    · rfl
    · split
      · exact abstract_liftN c j a (Nat.zero_le k)
      · rfl
  | sort => rfl
  | const n ls =>
    simp only [VExpr.inst, abstract]
    split
    · simp only [VExpr.inst, VExpr.instVar]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    · rfl
  | app _ _ ih1 ih2 => simp only [VExpr.inst, abstract, ih1, ih2]
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    have body := ih2 (j + 1)
    rw [Nat.add_right_comm j 1 k] at body
    simp only [VExpr.inst, abstract, ih1, body]

/-- the replacement commutes with the substitution of the last variable. -/
theorem abstract_inst (c : Name) (e a : VExpr) (k : Nat) :
    abstract c (e.inst a) k = (abstract c e (k + 1)).inst (abstract c a k) := by
  simpa using abstract_instN c e a 0 k

/-- the variables of the old context. -/
theorem lookup_abstract (c : Name) (A : VExpr) {Γ : List VExpr} {i : Nat} {T : VExpr}
    (h : Lookup Γ i T) : Lookup (abstractCtx c A Γ) i (abstract c T Γ.length) := by
  induction h with
  | zero => rw [List.length_cons, abstract_lift]; exact .zero
  | succ _ ih => rw [List.length_cons, abstract_lift]; exact .succ ih

/-- the new variable. -/
theorem lookup_new (c : Name) {A : VExpr} (closed : A.ClosedN) :
    ∀ Γ : List VExpr, Lookup (abstractCtx c A Γ) Γ.length A
  | [] => by have h : Lookup [A] 0 A.lift := .zero; rwa [closed.lift_eq] at h
  | T :: Γ => by
    have h : Lookup (abstractCtx c A (T :: Γ)) (Γ.length + 1) A.lift :=
      .succ (lookup_new c closed Γ)
    rwa [closed.lift_eq] at h

/-- **a constant without universe parameters can be replaced by a variable**. -/
theorem abstraction {B B' : VEnv} (ord : B.Ordered) {c : Name} {A : VExpr}
    (wf : B.IsType 0 [] A) (add : B.addConst c ⟨0, A⟩ = some B') {U : Nat} {Γ : List VExpr}
    {e1 e2 T : VExpr} (H : B'.IsDefEq U Γ e1 e2 T) :
    B.IsDefEq U (abstractCtx c A Γ) (abstract c e1 Γ.length) (abstract c e2 Γ.length)
      (abstract c T Γ.length) := by
  obtain ⟨new, equations, constants⟩ := addConst_inv add
  obtain ⟨_, formed⟩ := wf
  have known := ordered_known ord
  have old : ∀ {e : VExpr} (ls : List VLevel) (k : Nat), Known B e →
      abstract c (e.instL ls) k = e.instL ls :=
    fun ls k h => abstract_fresh new ((known_instL ls _).2 h) k
  induction H with
  | bvar h => exact .bvar (lookup_abstract c A h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | @constDF n ci ls ls' Γ found wf wf' len eq =>
    rw [constants] at found
    split at found
    · next here =>
      subst here
      cases found
      cases List.eq_nil_of_length_eq_zero len
      cases eq
      have level : A.instL [] = A := (IsDefEq.levelWF formed trivial).1.instL_id
      simp only [abstract, ite_true, level, abstract_fresh new (known_closed ord formed).1]
      exact .bvar (lookup_new c (formed.closedN ord trivial) Γ)
    · next other =>
      simp only [abstract, Ne.symm other, ite_false, old _ _ (known.1 found).choose_spec.1]
      exact .constDF found wf wf' len eq
  | appDF _ _ ih1 ih2 => rw [abstract_inst]; exact .appDF ih1 ih2
  | lamDF _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeqDF _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ ih1 ih2 => rw [abstract_inst, abstract_inst]; exact .beta ih1 ih2
  | eta _ ih =>
    simp only [abstract]
    rw [abstract_lift]
    exact .eta ih
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra found wf len =>
    rw [equations] at found
    have h := known.2 found
    rw [old _ _ h.1.1, old _ _ h.2.1, old _ _ h.1.2]
    exact .extra found wf len

/-- a term for the new variable has the same effect as the same term for the constant. -/
theorem abstract_interp {B : VEnv} {c : Name} {A : VExpr} (here : B.constants c = some ⟨0, A⟩)
    {s : Assignment} (closing : Closing s) {t : VExpr} (closed : t.ClosedN)
    (level : t.instL [] = t) {e : VExpr} (known : Known B e) {k : Nat} (bound : e.ClosedN k) :
    (interp s (abstract c e k)).inst t k = interp (s.set c t) e := by
  induction e generalizing k with
  | bvar i =>
    simp only [abstract, interp, VExpr.inst, VExpr.instVar]
    rw [ite_eq_left (show i < k from bound)]
  | sort => rfl
  | const n ls =>
    obtain ⟨ci, found, len⟩ := known
    simp only [abstract]
    split
    · next here' =>
      subst here'
      cases here.symm.trans found
      cases List.eq_nil_of_length_eq_zero len
      rw [interp_some (s.set_same ..), level]
      simp only [interp, VExpr.inst, VExpr.instVar, Nat.lt_irrefl, ite_false, ite_true]
      exact closed.liftN_eq (Nat.zero_le _)
    · next other =>
      simp only [interp, s.set_other t other]
      cases h : s n with
      | none => rfl
      | some u => exact (closing n u h).instL.instN_eq (Nat.zero_le _)
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [abstract, interp, VExpr.inst, ih1 known.1 bound.1, ih2 known.2 bound.2]

/-- giving the constant itself for the constant changes nothing. -/
theorem interp_self {B : VEnv} {c : Name} {A : VExpr} (here : B.constants c = some ⟨0, A⟩)
    {e : VExpr} (known : Known B e) : interp (Assignment.empty.set c (.const c [])) e = e := by
  induction e with
  | const n ls =>
    obtain ⟨ci, found, len⟩ := known
    by_cases same : n = c
    · subst same
      cases here.symm.trans found
      cases List.eq_nil_of_length_eq_zero len
      rw [interp_some (Assignment.set_same ..)]
      rfl
    · exact interp_none (Assignment.set_other _ _ same) ls
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [interp, ih1 known.1, ih2 known.2]
  | _ => rfl

end LeanTheory
