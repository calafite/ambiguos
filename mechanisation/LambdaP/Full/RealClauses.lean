/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealConversion

/-!
# running the clause of a source case

the clause of a source case is the body of a method under its binders. the branch of the runtime
case binds the retained fields, so a binder is a position of the environment or has no code. this
file defines what the clause of a term realises, and proves it for each way to type a term.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime} {Γ : Ctx} {σ : Sub} {ρ : Layout} {env : Val}
  {A B b t m x : Tm} {k : Bool} {i j : Nat}

/-- a function applied to one argument for each binder of a clause. a binder with a position reads
a realiser of its argument there. -/
inductive Entered (S : Signature) (R : Runtime) (env : Val) :
    Tm → Tm → List Binder → Tm → Tm → Prop where
  | done {T t} : Entered S R env T t [] T t
  | step {k A B t x position bs T y} : Typed S x A →
      (∀ i, position = some i → ∃ w, env.look i = some w ∧ Real S R A x w) →
      Entered S R env (B.inst x) (.app k t x) bs T y →
      Entered S R env (.pi k A B) t ((k, position) :: bs) T y

/-- what the clause of a term realises: the term applied to the arguments of its binders. -/
def RealClause (U S : Signature) (R : Runtime) (Γ : Ctx) (t A : Tm) : Prop :=
  ∀ {σ ρ env bs T z B u e}, SubTyped S σ Γ [] → Supplies S R Γ σ ρ env →
    Entered S R env B u bs T z → TypePath S B (A.subst σ) → Equal S u (t.subst σ) B →
    (methodBody (bs.map Prod.fst) t).isSome = true →
    eraseWith U totalName ρ (.body bs) t = some e → Realises R env e (Real S R T z)

/-- the same for each member of a spine whose types do not depend on earlier members. -/
def ClauseFields (U S : Signature) (R : Runtime) (Γ : Ctx) (s : Tm) (es : List Entry)
    (b : Sub) : Prop :=
  (∀ e ∈ es, e.binds = false) → ∀ {n m e}, s.get n = some m → es[n]? = some e →
    RealClause U S R Γ m (e.type.subst b)

/-- exposing the next abstraction of a method. -/
theorem methodBody_step {k ks} (eq : methodBody (k :: ks) m = some b) :
    ∃ D body, m = .lam k D body ∧ methodBody ks body = some b := by
  cases m <;> try cases eq
  case lam k' D body =>
    by_cases h : k = k'
    · subst h
      exact ⟨D, body, rfl, by simpa [methodBody] using eq⟩
    · simp [methodBody, h] at eq

/-- a binder with a position supplies the new variable, a binder without one supplies no code. -/
theorem Supplies.place {position : Option Nat} (h : Supplies S R Γ σ ρ env)
    (r : ∀ i, position = some i → ∃ w, env.look i = some w ∧ Real S R (A.subst σ) x w) :
    Supplies S R (A :: Γ) (Sub.cons x σ) (ρ.place position) env := by
  intro i B found n tail e fresh code
  cases found with
  | here =>
    rw [Tm.shift_subst_cons]
    cases position with
    | none => cases code
    | some i =>
      cases code
      obtain ⟨w, look, real⟩ := r i rfl
      intro _ _ _ ev
      cases ev with
      | var here =>
        rw [fresh.look, look] at here
        cases here
        exact real
  | there prev => rw [Tm.shift_subst_cons]; exact h prev fresh code

/-- the older variables are supplied under new entries of the environment. -/
theorem Supplies.under {n : Nat} {tail : Val} (h : Supplies S R Γ σ ρ env)
    (more : Extra env n tail) : Supplies S R Γ σ (ρ.under n) tail := by
  intro i B found d last e fresh code
  exact h found (more.append fresh) code

/-- a term under no binder is its own clause. -/
theorem RealTerm.whole {T z u : Tm} {e : Expr} (model : Interprets S S R)
    (h : RealTerm U S R Γ t A) (sub : SubTyped S σ Γ []) (supply : Supplies S R Γ σ ρ env)
    (entered : Entered S R env B u [] T z) (path : TypePath S B (A.subst σ))
    (eq : Equal S u (t.subst σ) B) (er : eraseWith U totalName ρ .term t = some e) :
    Realises R env e (Real S R T z) := by
  cases entered
  exact fun n i v run =>
    (path.symm.real model (h sub supply er n i v run)).equal model (.symm eq)

/-- a term which is not an abstraction has no clause under a binder. -/
theorem RealTerm.clause (model : Interprets S S R) (h : RealTerm U S R Γ t A)
    (other : ∀ k D b, t ≠ .lam k D b) : RealClause U S R Γ t A := by
  intro σ ρ env bs T z B u e sub supply entered path eq strip er
  cases bs with
  | nil => exact h.whole model sub supply entered path eq er
  | cons x xs =>
    obtain ⟨_, body⟩ := Option.isSome_iff_exists.1 strip
    obtain ⟨D, b, shape, _⟩ := methodBody_step body
    exact (other _ _ _ shape).elim

/-- the clause of a term is read at a convertible type. -/
theorem RealClause.conv (eq : Judg S Γ (.equal A B (.sort i))) (h : RealClause U S R Γ t A) :
    RealClause U S R Γ t B := by
  intro σ ρ env bs T z C u e sub supply entered path same strip er
  exact h sub supply entered (path.trans (.step (.symm (eq.subst sub)) .refl)) same strip er

/-- **the clause of an abstraction** enters its body with the position of the binder. -/
theorem RealClause.lam (sig : Ordered S) (model : Interprets S S R)
    (dom : Judg S Γ (.typed A (.sort i))) (cod : Judg S (A :: Γ) (.typed B (.sort j)))
    (term : Judg S (A :: Γ) (.typed b B)) (whole : RealTerm U S R Γ (.lam k A b) (.pi k A B))
    (ih : RealClause U S R (A :: Γ) b B) : RealClause U S R Γ (.lam k A b) (.pi k A B) := by
  intro σ ρ env bs T z C u e sub supply entered path eq strip er
  cases entered with
  | done => exact whole.whole model sub supply .done path eq er
  | @step k' A' B' _ x position bs _ _ arg read tail =>
    obtain ⟨_, body⟩ := Option.isSome_iff_exists.1 strip
    obtain ⟨D, c, shape, next⟩ := methodBody_step body
    injection shape with same _ inner
    subst same inner
    obtain ⟨first, rest⟩ := path.products model (eq.endpoints sig .nil).1 arg
    have tx := first.term arg
    have beta := Judg.beta (k := k) (dom.subst sub) (cod.subst (sub.up A)) (term.subst (sub.up A))
      tx
    have step := Judg.trans (Judg.appCong eq (.reflexive arg)) (rest.symm.equal beta)
    rw [Tm.subst_up_inst] at rest step
    have code : eraseWith U totalName (ρ.place position) (.body bs) b = some e := by
      cases k <;> simpa only [Output.body, eraseWith] using er
    refine ih (sub.cons tx) (supply.place fun i e => ?_) tail rest step
      (by rw [next]; rfl) code
    obtain ⟨w, look, real⟩ := read i e
    exact ⟨w, look, first.real model real⟩

/-- the empty spine has no member. -/
theorem ClauseFields.nil {b : Sub} : ClauseFields U S R Γ .nil [] b := by
  intro _ n m e get
  cases get

/-- one more member of a spine. -/
theorem ClauseFields.cons {s : Tm} {e : Entry} {es : List Entry} {c : Sub}
    (head : RealClause U S R Γ t (e.type.subst c))
    (tail : ClauseFields U S R Γ s es (if e.binds then Sub.cons t c else c)) :
    ClauseFields U S R Γ (.cons t s) (e :: es) c := by
  intro flat n m e' get found
  rw [flat e (List.mem_cons_self ..)] at tail
  cases n with
  | zero => cases get; cases found; exact head
  | succ n => exact tail (fun e m => flat e (List.mem_cons_of_mem _ m)) get found

end LambdaP.Full
