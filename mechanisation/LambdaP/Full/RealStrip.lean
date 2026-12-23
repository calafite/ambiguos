/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealConversion

/-!
# realisation after stripping method binders
-/

namespace LambdaP.Full

/-- extend a layout by a slot without changing the runtime environment. -/
def Layout.put (ρ : Layout) (slot : Slot) : Layout
  | 0 => slot
  | i+1 => ρ i

/-- a sequence of branch slots, last bound first. -/
def Layout.assign (ρ : Layout) (slots : List Slot) : Layout :=
  fun i depth => match slots.reverse[i]? with
    | some slot => slot depth
    | none => ρ (i - slots.reverse.length) depth

variable {U : Signature} {P : Program} {R : Runtime} {Γ : Ctx} {σ : Sub} {ρ : Layout}
  {env v : Val} {A t T z m M b : Tm} {e : Expr} {slots : List Slot}

/-- pushing the first slot leaves the remaining ones to be bound. -/
theorem Layout.assign_cons (ρ : Layout) (slot : Slot) (slots : List Slot) :
    ρ.assign (slot :: slots) = (ρ.put slot).assign slots := by
  funext i d
  simp only [assign, List.reverse_cons, List.length_append, List.length_singleton]
  by_cases h : i < slots.reverse.length
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega :
      slots.reverse.length ≤ i)]
    cases g : i - slots.reverse.length with
    | zero => rfl
    | succ k =>
      rw [show i - (slots.reverse.length + 1) = k by omega]
      rfl

/-- a delayed argument supplies the new variable even under a closure. -/
theorem Supplies.put {S slot x} (h : Supplies S R Γ σ ρ env)
    (r : Offers S R env (A.subst σ) x slot) :
    Supplies S R (A :: Γ) (Sub.cons x σ) (ρ.put slot) env := by
  intro i B found n tail e fresh code
  cases found with
  | here => rw [Tm.shift_subst_cons]; exact r fresh code
  | there prev => rw [Tm.shift_subst_cons]; exact h prev fresh code

/-- exposing the next abstraction in a method. -/
theorem methodBody_step {k ks} (eq : methodBody (k :: ks) m = some b) :
    ∃ D body, m = .lam k D body ∧ methodBody ks body = some b := by
  cases m <;> try cases eq
  case lam k' D body =>
    by_cases h : k = k'
    · subst h
      exact ⟨D, body, rfl, by simpa [methodBody] using eq⟩
    · simp [methodBody, h] at eq

/-- the stripped body realises the application of the method to all slots.
no evaluation is needed for a recursive call which is never demanded. -/
theorem Feed.strip (world : RealWorld P R) (runs : P.Runs R)
    (ext : Extends U P.sig) (names : Globals U P.sig R)
    (h : Feed P.sig R env A t slots T z) (d : Judg U Γ (.typed m M))
    (sub : SubTyped P.sig σ Γ []) (supply : Supplies P.sig R Γ σ ρ env)
    (path : TypePath P.sig A (M.subst σ)) (eq : Equal P.sig t (m.subst σ) A)
    (strip : methodBody (slots.map Slot.mark) m = some b)
    (er : eraseWith U totalName (ρ.assign slots) .term b = some e)
    (ev : RunsTo R env e v) : Real P.sig R T z v := by
  induction h generalizing Γ m M σ ρ with
  | done =>
    cases strip
    have term : RealTerm U P.sig R Γ b M :=
      d.erased world runs ext names (world.toShallowWorld.recursors runs ext)
    have same : ρ.assign [] = ρ := by funext i n; rfl
    rw [same] at er
    exact (path.symm.real world.model (ev.real (term sub supply er))).equal world.model (.symm eq)
  | @skip A B t x slot slots T z none arg tail ih =>
    have mark : slot.mark = false := by simp [Slot.mark, none 0]
    rw [List.map_cons, mark] at strip
    obtain ⟨D, body, rfl, next⟩ := methodBody_step strip
    obtain ⟨i, j, E, dom, cod, term, tail'⟩ := d.lambdaView ext sub
    have both : TypePath P.sig (.pi false A B) (.pi false (D.subst σ) (E.subst σ.up)) :=
      path.trans tail'.symm
    obtain ⟨first, rest⟩ := both.products world.model (eq.endpoints world.sig .nil).1 arg
    have tx := first.term arg
    have delayed : Offers P.sig R env (D.subst σ) x slot := by
      intro n tail e more code
      rw [none] at code
      cases code
    have beta := Judg.beta (k := false) (i := i) (j := j)
      ((dom.extend ext).subst sub) ((cod.extend ext).subst (sub.up D))
      ((term.extend ext).subst (sub.up D)) tx
    have step := Judg.trans (Judg.appCong eq (.reflexive arg)) (rest.symm.equal beta)
    rw [Tm.subst_up_inst] at rest step
    rw [Layout.assign_cons] at er
    exact ih term (sub.cons tx) (supply.put delayed) rest step next er
  | @step A B t x slot slots T z arg offer code _ ih =>
    have mark : slot.mark = true := code
    rw [List.map_cons, mark] at strip
    obtain ⟨D, body, rfl, next⟩ := methodBody_step strip
    obtain ⟨i, j, E, dom, cod, term, tail⟩ := d.lambdaView ext sub
    have both : TypePath P.sig (.pi true A B) (.pi true (D.subst σ) (E.subst σ.up)) :=
      path.trans tail.symm
    obtain ⟨first, rest⟩ := both.products world.model (eq.endpoints world.sig .nil).1 arg
    have tx := first.term arg
    have delayed : Offers P.sig R env (D.subst σ) x slot := by
      intro n tail e more code _ _ _ run
      exact first.real world.model (offer more code _ _ _ run)
    have beta := Judg.beta (k := true) (i := i) (j := j)
      ((dom.extend ext).subst sub) ((cod.extend ext).subst (sub.up D))
      ((term.extend ext).subst (sub.up D)) tx
    have step := Judg.trans (Judg.appCong eq (.reflexive arg)) (rest.symm.equal beta)
    rw [Tm.subst_up_inst] at rest step
    rw [Layout.assign_cons] at er
    exact ih term (sub.cons tx) (supply.put delayed) rest step next er

end LambdaP.Full
