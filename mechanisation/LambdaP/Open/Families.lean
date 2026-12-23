/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.Per

/-!
# equivalence laws for telescopes and families

related substitutions along a covered telescope can be swapped, composed and
routed through a third one. with these the relation of a family is symmetric,
transitive and closed under typed head expansion.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {Sg : Signature} 
/-- what is known about the semantic types which a family reaches. -/
structure Coherent (Sg : Signature) (Φ : Tm → Sem) (F : Family) (base : Sub) : Prop where
  per : ∀ Γ t c c' s s', Declared F Γ t → Tele Sg Φ Γ base base s s' c c' →
    Per Sg (t.subst c) (Φ (t.subst c))
  equal : ∀ Γ t c c' s s', Declared F Γ t → Tele Sg Φ Γ base base s s' c c' →
    ∃ i, Equal Sg (t.subst c) (t.subst c') (.sort i)
  swap : ∀ Γ t c c' s s' d u u', Declared F Γ t → Tele Sg Φ Γ base base s s' c c' →
    Tele Sg Φ Γ base base u u' c' d → Φ (t.subst c') = Φ (t.subst c)

variable {Φ : Tm → Sem} {F : Family} {base : Sub}

/-- related substitutions for a telescope reached from the base. -/
def At (Sg : Signature) (Φ : Tm → Sem) (base : Sub) (seen : List Tm) (l r : Sub) : Prop :=
  ∃ w w', Tele Sg Φ seen base base w w' l r

/-- one more related pair extends what is reached. -/
theorem At.snoc {seen l r t x y} (h : At Sg Φ base seen l r)
    (e : El Sg (Φ (t.subst l)) (t.subst l) x y) :
    At Sg Φ base (seen ++ [t]) (Sub.cons x l) (Sub.cons y r) := by
  obtain ⟨w, w', reach⟩ := h
  exact ⟨_, _, reach.append (.cons e .nil)⟩

/-- an element related on one side is related, swapped, on the other. -/
theorem Coherent.flipEl (co : Coherent Sg Φ F base) {seen t l r x y} (d : Declared F seen t)
    (there : At Sg Φ base seen l r) (back : At Sg Φ base seen r l)
    (e : El Sg (Φ (t.subst l)) (t.subst l) x y) :
    El Sg (Φ (t.subst r)) (t.subst r) y x := by
  obtain ⟨w, w', one⟩ := there
  obtain ⟨u, u', two⟩ := back
  obtain ⟨i, eq⟩ := co.equal _ _ _ _ _ _ d one
  rw [co.swap _ _ _ _ _ _ _ _ _ d one two]
  exact ((co.per _ _ _ _ _ _ d one).flip e).convert eq

/-- swapping related substitutions along the rest of a telescope. -/
theorem Tele.flipFrom (co : Coherent Sg Φ F base) :
    ∀ (Δ seen : List Tm) (b b' : Sub), CoveredAfter F seen Δ →
      At Sg Φ base seen b b' → At Sg Φ base seen b' b →
      ∀ s s' c c', Tele Sg Φ Δ b b' s s' c c' → Tele Sg Φ Δ b' b s' s c' c := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _ _ _ _ _ _ _ h; cases h; exact .nil
  | cons t ts ih =>
      intro seen b b' covered there back s s' c c' h
      cases h with
      | cons e rest =>
          have e' := co.flipEl covered.head there back e
          exact .cons e' (ih _ _ _ covered.tail (there.snoc e) (back.snoc e') _ _ _ _ rest)

/-- the empty telescope is reached. -/
theorem At.root : At Sg Φ base [] base base := ⟨_, _, .nil⟩

/-- **what is reached from the base can be swapped.** -/
theorem At.flipFrom (co : Coherent Sg Φ F base) {Γ l r} (covered : Covered F Γ)
    (h : At Sg Φ base Γ l r) : At Sg Φ base Γ r l := by
  obtain ⟨w, w', reach⟩ := h
  exact ⟨_, _, Tele.flipFrom co Γ [] _ _ covered.after .root .root _ _ _ _ reach⟩

/-- related spines have one member for each entry. -/
theorem Tele.shaped {Γ b b' s s' c c'} (h : Tele Sg Φ Γ b b' s s' c c') :
    Shaped Γ.length s ∧ Shaped Γ.length s' := by
  induction h with
  | nil => exact ⟨.nil, .nil⟩
  | cons _ _ ih => exact ⟨.cons ih.1, .cons ih.2⟩

/-- composing related substitutions along the rest of a telescope. -/
theorem Tele.chainFrom (co : Coherent Sg Φ F base) :
    ∀ (Δ seen : List Tm) (a b c : Sub), Covered F seen → CoveredAfter F seen Δ →
      At Sg Φ base seen a b → At Sg Φ base seen b c →
      ∀ s t u x y z, Tele Sg Φ Δ a b s t x y → Tele Sg Φ Δ b c t u y z →
        Tele Sg Φ Δ a c s u x z := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ one two; cases one; cases two; exact .nil
  | cons head ts ih =>
      intro seen a b c passed covered first second s t u x y z one two
      cases one with
      | cons e rest =>
          cases two with
          | cons e' rest' =>
              have d := covered.head
              obtain ⟨w, w', reach⟩ := first
              obtain ⟨v, v', reach'⟩ := At.flipFrom co passed ⟨w, w', reach⟩
              obtain ⟨i, eq⟩ := co.equal _ _ _ _ _ _ d reach
              have same := co.swap _ _ _ _ _ _ _ _ _ d reach reach'
              have moved := (same ▸ e' : El Sg (Φ (head.subst a)) (head.subst b) _ _)
              have joined := (co.per _ _ _ _ _ _ d reach).chain e (moved.convert (.symm eq))
              exact .cons joined (ih _ _ _ _ (passed.snoc d) covered.tail
                (At.snoc ⟨w, w', reach⟩ e) (second.snoc e') _ _ _ _ _ _ rest rest')

/-- **what is reached from the base can be composed.** -/
theorem At.chain (co : Coherent Sg Φ F base) {Γ a b c} (covered : Covered F Γ)
    (first : At Sg Φ base Γ a b) (second : At Sg Φ base Γ b c) : At Sg Φ base Γ a c := by
  obtain ⟨w, w', one⟩ := first
  obtain ⟨v, v', two⟩ := second
  have empty : Covered F [] := fun before _ _ shape => by cases before <;> cases shape
  have middle : w' = v := by
    refine one.shaped.2.injective base two.shaped.1 ?_
    rw [← one.extends_.2, ← two.extends_.1]
  subst middle
  exact ⟨_, _, Tele.chainFrom co Γ [] _ _ _ empty covered.after .root .root _ _ _ _ _ _ one two⟩

/-- spines over a covered telescope can be swapped. -/
theorem Spines.flip (co : Coherent Sg Φ F base) {Γ a b} (covered : Covered F Γ)
    (h : Spines Sg Φ Γ base a b) : Spines Sg Φ Γ base b a := by
  obtain ⟨_, _, one⟩ := h
  exact ⟨_, _, Tele.flipFrom co Γ [] _ _ covered.after .root .root _ _ _ _ one⟩

end LambdaP.Full.Open
