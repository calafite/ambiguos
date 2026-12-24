/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Booleans

/-!
# the depth must cover the earlier run facts

the example after theorem 3 of the paper. a constant has the inhabitant `false` and the body `true`.
the first run fact says that it is true, and needs one unfolding. the second run fact is about
a constant function, equal to `true`, applied to the first one, and needs no unfolding. the evaluator
is adequate. at depth zero there is still no interpretation, because no proof can replace the
first fact in a consistent base. so the depth of a fact must also cover the facts it depends on.
-/

set_option autoImplicit false

namespace LeanTheory.Dependency

open Lean4Lean VEnv

/-- a constant with inhabitant `false` and body `true`. -/
def answer (c : Name) : Member where
  name := c
  type := .const `Bool []
  witness := .const `Bool.false []
  body := .const `Bool.true []

/-- the first test: the constant itself. -/
def direct (c : Name) : VExpr := .const c []

/-- the second test: a constant function applied to the proof of the first fact. -/
def discarding (c r : Name) : VExpr :=
  .app (.lam (isTrue (direct c)) (.const `Bool.true [])) (.const r [])

/-- the constant and the first run fact. -/
def early (c r : Name) : List Stage := [.fact r 0 (direct c), .block 0 [answer c]]

/-- the whole signature, the latest step first. -/
def signature (c r q : Name) : List Stage := .fact q 0 (discarding c r) :: early c r

/-- the first run has one unfolding and the second has none. -/
def accepts (c r : Name) (b : VExpr) (u : Nat) : Prop :=
  b = direct c ∧ u = 1 ∨ b = discarding c r ∧ u = 0

/-- three different names which the base does not use. -/
structure Fresh (E : VEnv) (c r q : Name) : Prop where
  /-- the name of the constant is new. -/
  first : E.constants c = none
  /-- the name of the first fact is new. -/
  second : E.constants r = none
  /-- the name of the second fact is new. -/
  third : E.constants q = none
  /-- the first two names differ. -/
  ne₁ : c ≠ r
  /-- the first and the last names differ. -/
  ne₂ : c ≠ q
  /-- the last two names differ. -/
  ne₃ : r ≠ q

/-- every fact of the signature is accepted with at most one unfolding. -/
theorem counts {c r q : Name} {k : Nat} (le : 1 ≤ k) :
    ∀ h n b, .fact h n b ∈ signature c r q → ∃ u, accepts c r b u ∧ u ≤ k := by
  intro name n b mem
  simp only [signature, early, List.mem_cons, Stage.fact.injEq, reduceCtorEq,
    List.not_mem_nil, or_false] at mem
  rcases mem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨0, .inr ⟨rfl, rfl⟩, by omega⟩
  · exact ⟨1, .inl ⟨rfl, rfl⟩, le⟩

/-- a new name can be declared. -/
theorem addConst_new {B : VEnv} {n : Name} (new : B.constants n = none) (ci : VConstant) :
    ∃ B', B.addConst n ci = some B' := by
  simp [addConst, new]

/-- the value of the constant at a depth. -/
def value (c : Name) (k : Nat) : VExpr := iterate .empty [answer c] k (answer c)

/-- at depth zero the constant is `false`. -/
theorem value_zero (c : Name) : value c 0 = .const `Bool.false [] := rfl

/-- at every other depth it is `true`. -/
theorem value_succ (c : Name) (k : Nat) : value c (k + 1) = .const `Bool.true [] := rfl

section
variable {E : VEnv} (h : HasBooleans E) {c r q : Name}
include h

/-- the constant is a boolean at every depth. -/
theorem value_typed (k : Nat) : E.HasType 0 [] (value c k) (.const `Bool []) :=
  match k with
  | 0 => h.no_typed
  | _ + 1 => h.yes_typed

/-- the signature is well formed over every base with booleans and equality. -/
theorem staged (new : Fresh E c r q) : ∃ B, Staged E (signature c r q) B := by
  obtain ⟨B₁, add₁⟩ := addConst_new new.first ⟨0, .const `Bool []⟩
  have at₁ := (addConst_inv add₁).2.2
  obtain ⟨B₂, add₂⟩ := addConst_new (B := B₁) (n := r)
    (by rw [at₁, ite_eq_right new.ne₁]; exact new.second) ⟨0, isTrue (direct c)⟩
  have at₂ := (addConst_inv add₂).2.2
  obtain ⟨B₃, add₃⟩ := addConst_new (B := B₂) (n := q)
    (by rw [at₂, ite_eq_right new.ne₃, at₁, ite_eq_right new.ne₂]; exact new.third)
    ⟨0, isTrue (discarding c r)⟩
  have h₁ := h.mono (addConst_le add₁)
  have h₂ := h₁.mono (addConst_le add₂)
  have constant₁ : B₁.HasType 0 [] (direct c) (.const `Bool []) :=
    HasType.const (addConst_self add₁) nofun rfl
  have constant₂ := constant₁.mono (addConst_le add₂)
  have proof : B₂.HasType 0 [] (.const r []) (isTrue (direct c)) :=
    HasType.const (addConst_self add₂) nofun rfl
  refine ⟨B₃, .fact (.fact (.block .nil ?_ ?_ ?_ ?_) ⟨_, h₁.isTrue_typed constant₁⟩ add₂)
    ⟨_, h₂.isTrue_typed ?_⟩ add₃⟩
  · intro m mem
    cases List.mem_singleton.1 mem
    exact ⟨_, h.bool_typed⟩
  · intro m mem
    cases List.mem_singleton.1 mem
    exact h.no_typed
  · intro m mem
    cases List.mem_singleton.1 mem
    exact h.yes_typed
  · exact add₁
  · exact HasType.app (B := .const `Bool [])
      (.lam (h₂.isTrue_typed constant₂) h₂.yes_typed) proof

/-- an assignment at depth `k` for the first two steps has the value of the constant, and a proof that
it is true. -/
theorem early_inv (new : Fresh E c r q) {k : Nat} {s : Assignment}
    (at_depth : Unrolled E k (early c r) s) :
    ∃ p, E.HasType 0 [] p (isTrue (value c k)) ∧ s = (Assignment.empty.set c (value c k)).set r p ∧
      ∀ {n ci}, E.constants n = some ci → s n = none := by
  cases at_depth with
  | @fact _ _ _ _ _ p before proof =>
    cases before with
    | block before =>
      cases before
      have keep : ∀ {n ci}, E.constants n = some ci →
          Assignment.empty.set c (value c k) n = none := by
        intro n ci found
        exact Assignment.set_other _ _ (by rintro rfl; simp [new.first] at found)
      refine ⟨p, ?_, rfl, fun {n ci} found => ?_⟩
      · change E.HasType 0 [] p (interp (Assignment.empty.set c (value c k)) _) at proof
        rw [h.interp_isTrue keep, direct, interp_some (Assignment.set_same ..)] at proof
        cases k <;> exact proof
      · exact (Assignment.set_other _ _ (by rintro rfl; simp [new.second] at found)).trans
          (keep found)

/-- the second fact is provable over every assignment at any depth, if there is one. -/
theorem discarding_proof (new : Fresh E c r q) {k : Nat} {s : Assignment}
    (at_depth : Unrolled E k (early c r) s) :
    ∃ p, E.HasType 0 [] p (interp s (isTrue (discarding c r))) := by
  obtain ⟨p, proof, rfl, keep⟩ := early_inv h new at_depth
  have closed : interp ((Assignment.empty.set c (value c k)).set r p) (discarding c r) =
      .app (.lam (isTrue (value c k)) (.const `Bool.true [])) (p.instL []) := by
    have value_level : (value c k).instL [] = value c k := by cases k <;> rfl
    simp only [discarding, interp, h.interp_isTrue keep, direct, keep h.yes,
      Assignment.set_same, Assignment.set_other _ _ new.ne₁, value_level]
  have level : p.instL [] = p := (IsDefEq.levelWF proof trivial).1.instL_id
  rw [h.interp_isTrue keep, closed, level]
  exact ⟨_, h.isTrue_proof (.beta (B := .const `Bool []) h.yes_typed proof)⟩

/-- **the evaluator of the example is adequate**. -/
theorem adequate (new : Fresh E c r q) : Adequate E (accepts c r) (signature c r q) := by
  intro later name n b earlier eq u accepted k le s at_depth
  match later, eq with
  | [], eq =>
    cases eq
    exact discarding_proof h new at_depth
  | [_], eq =>
    cases eq
    obtain ⟨_, rfl⟩ | ⟨wrong, _⟩ := accepted
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      cases at_depth with
      | block before =>
        cases before
        have keep : ∀ {n ci}, E.constants n = some ci →
            Assignment.empty.set c (value c (k + 1)) n = none := by
          intro n ci found
          exact Assignment.set_other _ _ (by rintro rfl; simp [new.first] at found)
        change ∃ p, E.HasType 0 [] p (interp (Assignment.empty.set c (value c (k + 1))) _)
        rw [h.interp_isTrue keep, direct, interp_some (Assignment.set_same ..)]
        exact ⟨_, h.isTrue_proof h.yes_typed⟩
    · cases wrong
  | [_, _], eq => simp [signature, early] at eq
  | _ :: _ :: _ :: _, eq => simp [signature, early] at eq

/-- at depth zero the constant and the first fact have no interpretation over a consistent base. -/
theorem no_early (new : Fresh E c r q)
    (consistent : ¬ ∃ p, E.HasType 0 [] p (isTrue (.const `Bool.false []))) :
    ¬ ∃ s, Unrolled E 0 (early c r) s :=
  fun ⟨_, at_depth⟩ =>
    have ⟨p, proof, _⟩ := early_inv h new at_depth
    consistent ⟨p, proof⟩

/-- **the example after theorem 3**. over a consistent base with booleans and equality, the evaluator
is adequate and accepts the second fact with no unfolding, and the signature has no interpretation
at depth zero. it has one exactly at the depths which cover the first fact too. -/
theorem depth_covers_dependencies (new : Fresh E c r q)
    (base : E.Ordered)
    (consistent : ¬ ∃ p, E.HasType 0 [] p (isTrue (.const `Bool.false []))) :
    Adequate E (accepts c r) (signature c r q) ∧
      accepts c r (discarding c r) 0 ∧
      ∀ k, (∃ s, Unrolled E k (signature c r q) s) ↔ 1 ≤ k := by
  refine ⟨adequate h new, .inr ⟨rfl, rfl⟩, fun k => ⟨?_, fun le => ?_⟩⟩
  · rintro ⟨_, at_depth⟩
    cases at_depth with
    | fact before _ =>
      cases k with
      | zero => exact (no_early h new consistent ⟨_, before⟩).elim
      | succ k => omega
  · obtain ⟨_, formed⟩ := staged h new
    exact (unrolling base formed (adequate h new) (counts le)).1

/-- the remark on adequacy after the example: let an opaque boolean belong to the base instead of the
signature. then the base does not prove that it is true, whatever its compiled value is, because
reading it as `false` would prove `false = true`. so an evaluator which accepts this fact is not
adequate, and such a constant belongs to the signature. -/
theorem opaque_unprovable (base : E.Ordered) {B : VEnv}
    (add : E.addConst c ⟨0, .const `Bool []⟩ = some B)
    (consistent : ¬ ∃ p, E.HasType 0 [] p (isTrue (.const `Bool.false []))) :
    ¬ ∃ p, B.HasType 0 [] p (isTrue (.const c [])) := by
  rintro ⟨p, proof⟩
  have ext : Extends E [⟨⟨0, .const `Bool []⟩, c⟩] B := .cons .nil ⟨_, h.bool_typed⟩ add
  have reading : Interpretation E [⟨⟨0, .const `Bool []⟩, c⟩]
      (Assignment.empty.set c (.const `Bool.false [])) := .cons .nil h.no_typed
  have out := (reading.translation ext base).isDefEq base proof
  rw [h.interp_isTrue (reading.keep ext), interp_some (Assignment.set_same ..)] at out
  exact consistent ⟨_, out⟩

end

end LeanTheory.Dependency
