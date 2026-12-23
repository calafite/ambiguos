/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.HypothesisTerm

/-!
# reading the recursion hypotheses along the fields

the reduct of the eliminator finds each recursive field by its position in the
whole field spine. this file rewrites that global description into one that
follows the fields in order, which is the order of the semantic induction.
-/

namespace LambdaP.Full

/-- drops the first `n` members of a spine. -/
def Tm.dropN : Nat → Tm → Tm
  | 0, a => a
  | n + 1, .cons _ s => Tm.dropN n s
  | _ + 1, a => a

/-- the recursion hypotheses read along the fields, each with the closing
substitution at its own position. -/
def hypSpine (f : Nat) (params motives methods : Tm) : List Arg → Sub → Tm → Tm
  | [], _, _ => .nil
  | .ordinary _ _ :: rest, l, .cons x s => hypSpine f params motives methods rest (Sub.cons x l) s
  | .recursive _ ds j ix :: rest, l, .cons x s =>
      .cons (hypLam f params motives methods l ds j ix x) (hypSpine f params motives methods rest l s)
  | _ :: _, _, _ => .nil

/-- passing a field spine entry by entry. -/
theorem fieldSub_append (es₁ es₂ : List Entry) (A : Tm) (σ : Sub) :
    fieldSub (es₁ ++ es₂) A σ = fieldSub es₂ (A.dropN es₁.length) (fieldSub es₁ A σ) := by
  induction es₁ generalizing A σ with
  | nil => rfl
  | cons e es ih => cases A <;> simp [fieldSub, Tm.dropN, ih]

/-- the position of a member of a spine after dropping some. -/
theorem Tm.get_dropN (A : Tm) (n : Nat) : (A.dropN n).get 0 = A.get n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => cases A <;> simp [Tm.dropN, Tm.get, ih]

/-- dropping from a spine of known length. -/
theorem Tm.dropN_shape {A : Tm} (sp : A.IsSpine) (n : Nat) :
    (A.dropN n).IsSpine ∧ (A.dropN n).length = A.length - n := by
  induction n generalizing A with
  | zero => exact ⟨sp, rfl⟩
  | succ n ih =>
    cases A with
    | nil => simp [Tm.dropN, Tm.length, Tm.IsSpine]
    | cons x s =>
      have := ih (A := s) sp
      simp only [Tm.dropN, Tm.length]
      exact ⟨this.1, by rw [this.2]; omega⟩
    | _ => exact sp.elim

/-- the entries of a split constructor. -/
theorem entries_append (f n : Nat) (xs ys : List Arg) (o : Nat) :
    entries f n o (xs ++ ys) = entries f n o xs ++ entries f n (o + ordinals xs) ys := by
  induction xs generalizing o with
  | nil => simp [ordinals, entries]
  | cons a xs ih =>
    cases a with
    | ordinary k t =>
      simp only [List.cons_append, entries, Arg.isOrdinary, ite_true, ih, ordinals,
        List.filterMap_cons, Arg.ordinary?, List.length_cons]
      rw [show o + 1 + (List.filterMap Arg.ordinary? xs).length =
        o + ((List.filterMap Arg.ordinary? xs).length + 1) by omega]
    | recursive k ds j ix =>
      simp only [List.cons_append, entries, Arg.isOrdinary, ih, ordinals,
        List.filterMap_cons, Arg.ordinary?]
      rfl


/-- dropping one more member. -/
theorem Tm.dropN_succ (A : Tm) (n : Nat) : A.dropN (n + 1) = (A.dropN n).dropN 1 := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => cases A <;> simp [Tm.dropN, ih]

/-- a spine of positive length starts with a member. -/
theorem Tm.cons_of_length {D : Tm} {n : Nat} (sp : D.IsSpine) (len : D.length = n + 1) :
    ∃ x s, D = .cons x s ∧ s.IsSpine ∧ s.length = n := by
  cases D with
  | cons x s => exact ⟨x, s, rfl, sp, by simpa [Tm.length] using len⟩
  | nil => simp [Tm.length] at len
  | _ => exact sp.elim

/-- one recursive field adds one abstraction, found at its position. -/
theorem hypotheses_cons (f : Nat) (P MS HS : Tm) (base : Sub) (A : Tm) (pos : Nat)
    (flags : List Bool) (k : Bool) (ds : List (Bool × Tm)) (j : Nat) (ix : Tm) (rest)
    (es : List Entry) :
    hypotheses f P MS HS base A ((pos, flags, k, ds, j, ix) :: rest) es =
      .cons (hypLam f P MS HS (fieldSub (es.take pos) A base) ds j ix ((A.get pos).getD .nil))
        (hypotheses f P MS HS base A rest es) := rfl

/-- **the recursion hypotheses are those read along the fields.** -/
theorem hypotheses_reindex (f : Nat) (F : Family) (P MS HS : Tm) (base : Sub) (A : Tm)
    (args : List Arg) (asp : A.IsSpine) (alen : A.length = args.length) :
    ∀ (rest before : List Arg), args = before ++ rest →
      hypotheses f P MS HS base A (recursives (flagsOf before) before.length rest)
        (entries f F.params.length 0 args) =
      hypSpine f P MS HS rest (fieldSub (entries f F.params.length 0 before) A base)
        (A.dropN before.length) := by
  intro rest
  induction rest with
  | nil => intro before _; simp [recursives, hypotheses, hypSpine]
  | cons arg rest ih =>
    intro before split
    have shape := Tm.dropN_shape asp before.length
    have len : (A.dropN before.length).length = rest.length + 1 := by
      rw [shape.2, alen, split]; simp
    obtain ⟨x, s, e, ssp, slen⟩ := Tm.cons_of_length shape.1 len
    have step : A.dropN (before ++ [arg]).length = s := by
      rw [List.length_append, List.length_singleton, Tm.dropN_succ, e]; rfl
    have base_eq : (entries f F.params.length 0 before).length = before.length :=
      entries_length _ _ _ _
    have next := ih (before ++ [arg]) (by rw [split, List.append_assoc]; rfl)
    rw [step, flagsOf_snoc, List.length_append, List.length_singleton,
      entries_append, fieldSub_append, base_eq, e] at next
    rw [e]
    cases arg with
    | ordinary k t =>
      simpa [recursives, entries, fieldSub, Arg.isOrdinary, hypSpine] using next
    | recursive k ds j ix =>
      have cut : (entries f F.params.length 0 args).take before.length =
          entries f F.params.length 0 before := by
        rw [split, entries_append, ← base_eq, List.take_left]
      simp only [recursives, hypotheses_cons, hypSpine, cut]
      have field : (A.get before.length).getD .nil = x := by
        rw [← Tm.get_dropN, e]; rfl
      rw [field]
      simp [entries, fieldSub, Arg.isOrdinary] at next
      rw [next]

end LambdaP.Full
