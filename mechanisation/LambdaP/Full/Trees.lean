/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Environment

/-!
# primitive equations on trees
-/

namespace LambdaP.Full

/-- runtime encoding of a table key. -/
def Skeleton.value : Skeleton → Val
  | .lit n => .lit n
  | .con f j c a => .con (tag f j c) a.value
  | .nil => .nil
  | .cons h t => .pair h.value t.value

/-- the runtime encoding distinguishes every pair of keys. -/
theorem Skeleton.value_inj {k l : Skeleton} (h : k.value = l.value) : k = l := by
  induction k generalizing l <;> cases l <;> simp [value] at h ⊢
  · exact h
  · rename_i ih _ _ _ _
    obtain ⟨rfl, rfl, rfl⟩ := tag_inj h.1
    exact ⟨rfl, rfl, rfl, ih h.2⟩
  · rename_i ih it _ _
    exact ⟨ih h.1, it h.2⟩

variable {S T : Signature} {p : Primitive} {a b out : Tm} {v w : Val} {k : Bool}

/-- a canonical term has exactly the key encoded by its runtime tree. -/
theorem Canonical.key (h : Canonical S k a v) :
    ∃ key, a.skeleton = some key ∧ key.value = v := by
  induction h with
  | lit => exact ⟨.lit _, rfl, rfl⟩
  | nil => exact ⟨.nil, rfl, rfl⟩
  | con _ _ _ _ _ _ _ ih =>
    obtain ⟨key, e, rfl⟩ := ih
    exact ⟨.con _ _ _ key, by simp [Tm.skeleton, e], rfl⟩
  | cons _ _ ha hb =>
    obtain ⟨x, e, rfl⟩ := ha
    obtain ⟨y, d, rfl⟩ := hb
    exact ⟨.cons x y, by simp [Tm.skeleton, e, d], rfl⟩

/-- deep evaluation leaves a canonical term unchanged. -/
theorem Canonical.deep (h : Canonical S k a v) : Red T .deep a a := by
  induction h with
  | lit => exact .deepLit
  | nil => exact .deepNil
  | con _ _ _ _ _ _ _ ih => exact .deepCon ih
  | cons _ _ ha hb => exact .deepCons ha hb

/-- one runtime input selects one kernel answer in every extension. -/
theorem Canonical.lookup (ha : Canonical S k a v) (hb : Canonical T k b v) (p : Primitive) :
    p.lookup a = p.lookup b := by
  obtain ⟨x, e, rfl⟩ := ha.key
  obtain ⟨y, d, eq⟩ := hb.key
  cases Skeleton.value_inj eq
  rw [Primitive.lookup, Primitive.lookup, e, d]

/-- a table restriction agrees with the kernel even at a new spelling. -/
theorem Primitive.Restriction.agrees {δ} (h : p.Restriction S δ)
    (tree : Canonical T true a v) (runtime : δ v = some w) (entry : p.lookup a = some out) :
    Canonical S false out w := by
  obtain ⟨b, t, hb, e, hw⟩ := h v w runtime
  rw [tree.lookup hb, e] at entry
  cases entry
  exact hw

/-- every successful lookup has a typed representative in the declaring prefix. -/
theorem Primitive.Checked.representative (h : p.Checked S) (tree : Canonical T true a v)
    (entry : p.lookup a = some out) :
    ∃ b w, Canonical S true b v ∧ Judg S [] (.fields b (bound p.args) blank) ∧
      Typed S out (p.result.instSpine b) ∧ Canonical S false out w := by
  obtain ⟨key, e, rfl⟩ := tree.key
  rw [Primitive.lookup, e, Option.bind_some] at entry
  obtain ⟨b, u, w, eq, hb, db, d, hw⟩ := h.entries _ _ entry
  obtain ⟨l, hl, rfl⟩ := hb.key
  rw [eq] at hl
  cases hl
  exact ⟨b, w, hb, db, d, hw⟩

/-- transport a dependent answer from its representative to equal arguments. -/
theorem Primitive.Checked.transport (h : p.Checked S) (ext : Extends S T)
    (args : Judg S [] (.fields b (bound p.args) blank))
    (answer : Typed S out (p.result.instSpine b))
    (eq : Judg T [] (.fieldsEqual b a (bound p.args) blank)) :
    Typed T out (p.result.instSpine a) := by
  obtain ⟨i, d⟩ := h.result.1
  exact .conv (answer.extend ext) ((d.extend ext).functional (args.extend ext).arguments eq.argumentsEq)

end LambdaP.Full
