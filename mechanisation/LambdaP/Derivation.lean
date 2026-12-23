/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Realisability
import LambdaP.Run

/-!
# typing derivations and the fundamental theorem

a typing derivation here carries, as indices, the erased expression and its
denotation as a Lean term. a context says which runtime environments realise
each of its values, and an erased variable occupies no runtime slot. the
fundamental theorem states that every derivable expression is realised by its
denotation, so no realisation hypothesis is left to the caller.

global references need no special rule for partial constants: an unrolled
constant at some depth is a global whose body refers to lower depths, and its
derivation is finite.

covered: dependent products with kept and erased arguments, local
definitions, booleans, natural numbers with case analysis and primitive
recursion, erased proofs, transport, the empty type, quotients and globals.
accessibility recursion and the thunked trees are proved rule by rule in the
realisability file but are not constructors here.
-/

namespace LambdaP

open SemType

/-- a context: the values of its variables and the runtime environments which
realise them. -/
structure Context where
  Env : Type
  real : Val → Env → Prop

namespace Context

/-- the context without variables. -/
def empty : Context := ⟨Unit, fun _ _ => True⟩

/-- a variable which occupies a runtime slot. -/
def keep (Γ : Context) (A : Γ.Env → SemType.{1}) : Context where
  Env := (γ : Γ.Env) × (A γ).carrier
  real env p := ∃ head tail, env = .pair head tail ∧ (A p.1).real head p.2 ∧ Γ.real tail p.1

/-- an erased variable: known to the denotation, absent at runtime. -/
def drop (Γ : Context) (D : Γ.Env → Type) : Context where
  Env := (γ : Γ.Env) × D γ
  real env p := Γ.real env p.1

end Context

/-- the semantic type of an erased proof. -/
def SemType.erasedProof (P : Prop) : SemType.{1} where
  carrier := PLift P
  real _ _ := True

/-- the variable rule. the index counts runtime slots only. -/
inductive Looks : (Γ : Context) → (A : Γ.Env → SemType.{1}) → Nat →
    ((γ : Γ.Env) → (A γ).carrier) → Prop where
  | here {Γ : Context} {A : Γ.Env → SemType.{1}} :
      Looks (Γ.keep A) (fun p => A p.1) 0 (fun p => p.2)
  | there {Γ : Context} {A B : Γ.Env → SemType.{1}} {index t} :
      Looks Γ A index t → Looks (Γ.keep B) (fun p => A p.1) (index + 1) (fun p => t p.1)
  | erased {Γ : Context} {A : Γ.Env → SemType.{1}} {D : Γ.Env → Type} {index t} :
      Looks Γ A index t → Looks (Γ.drop D) (fun p => A p.1) index (fun p => t p.1)

/-- a variable is found in every realising environment. -/
theorem Looks.sound {Γ A index t} (found : Looks Γ A index t) :
    ∀ env γ, Γ.real env γ → ∃ value, env.look index = some value ∧ (A γ).real value (t γ) := by
  induction found with
  | here =>
      rintro env p ⟨head, tail, rfl, good, _⟩
      exact ⟨head, rfl, good⟩
  | there _ ih =>
      rintro env p ⟨head, tail, rfl, _, rest⟩
      exact ih tail p.1 rest
  | erased _ ih =>
      intro env p good
      exact ih env p.1 good

/-- the body of the compiled primitive recursion over a natural number. -/
def natRecBody (name : Name) (zero succ : Expr) : Expr :=
  .lam (.case (.var 0)
    (.alt 0 zero (.alt 1 (.letE (.app (.glob name) (.var 0)) succ) .noalt)))

/-- typing derivations over one runtime. -/
inductive Derives (run : Runtime) : (Γ : Context) → (A : Γ.Env → SemType.{1}) → Expr →
    ((γ : Γ.Env) → (A γ).carrier) → Prop where
  | var {Γ A index t} : Looks Γ A index t → Derives run Γ A (.var index) t
  | lam {Γ : Context} {A : Γ.Env → SemType.{1}}
      {B : (γ : Γ.Env) → (A γ).carrier → SemType.{1}}
      {f : (γ : Γ.Env) → (a : (A γ).carrier) → (B γ a).carrier} {body} :
      Derives run (Γ.keep A) (fun p => B p.1 p.2) body (fun p => f p.1 p.2) →
      Derives run Γ (fun γ => pi run (A γ) (B γ)) (.lam body) f
  | app {Γ : Context} {A : Γ.Env → SemType.{1}}
      {B : (γ : Γ.Env) → (A γ).carrier → SemType.{1}}
      {f : (γ : Γ.Env) → (a : (A γ).carrier) → (B γ a).carrier}
      {a : (γ : Γ.Env) → (A γ).carrier} {function argument} :
      Derives run Γ (fun γ => pi run (A γ) (B γ)) function f →
      Derives run Γ A argument a →
      Derives run Γ (fun γ => B γ (a γ)) (.app function argument) (fun γ => f γ (a γ))
  | lam0 {Γ : Context} {D : Γ.Env → Type} {B : (γ : Γ.Env) → D γ → SemType.{1}}
      {f : (γ : Γ.Env) → (a : D γ) → (B γ a).carrier} {body} :
      Derives run (Γ.drop D) (fun p => B p.1 p.2) body (fun p => f p.1 p.2) →
      Derives run Γ (fun γ => pi0 (B γ)) body f
  | app0 {Γ : Context} {D : Γ.Env → Type} {B : (γ : Γ.Env) → D γ → SemType.{1}}
      {f : (γ : Γ.Env) → (a : D γ) → (B γ a).carrier} {function} :
      Derives run Γ (fun γ => pi0 (B γ)) function f →
      (a : (γ : Γ.Env) → D γ) →
      Derives run Γ (fun γ => B γ (a γ)) function (fun γ => f γ (a γ))
  | letE {Γ : Context} {A : Γ.Env → SemType.{1}}
      {B : (γ : Γ.Env) → (A γ).carrier → SemType.{1}}
      {a : (γ : Γ.Env) → (A γ).carrier}
      {b : (γ : Γ.Env) → (x : (A γ).carrier) → (B γ x).carrier} {bound body} :
      Derives run Γ A bound a →
      Derives run (Γ.keep A) (fun p => B p.1 p.2) body (fun p => b p.1 p.2) →
      Derives run Γ (fun γ => B γ (a γ)) (.letE bound body) (fun γ => b γ (a γ))
  | truth {Γ : Context} (b : Bool) :
      Derives run Γ (fun _ => bool) (.con (cond b 1 0) .nil) (fun _ => b)
  | cond {Γ : Context} {C : Γ.Env → Bool → SemType.{1}} {c : Γ.Env → Bool}
      {x : (γ : Γ.Env) → (C γ false).carrier} {y : (γ : Γ.Env) → (C γ true).carrier}
      {scrutinee no yes} :
      Derives run Γ (fun _ => bool) scrutinee c →
      Derives run Γ (fun γ => C γ false) no x →
      Derives run Γ (fun γ => C γ true) yes y →
      Derives run Γ (fun γ => C γ (c γ))
        (.case scrutinee (.alt 0 no (.alt 1 yes .noalt)))
        (fun γ => Bool.rec (motive := fun b => (C γ b).carrier) (x γ) (y γ) (c γ))
  | zero {Γ : Context} : Derives run Γ (fun _ => nat) (.con 0 .nil) (fun _ => (0 : Nat))
  | succ {Γ : Context} {n : Γ.Env → Nat} {e} :
      Derives run Γ (fun _ => nat) e n →
      Derives run Γ (fun _ => nat) (.con 1 (.pair e .nil)) (fun γ => (n γ + 1 : Nat))
  | natCase {Γ : Context} {C : Γ.Env → Nat → SemType.{1}} {n : Γ.Env → Nat}
      {x : (γ : Γ.Env) → (C γ 0).carrier}
      {y : (γ : Γ.Env) → (m : Nat) → (C γ (m + 1)).carrier} {scrutinee zero succ} :
      Derives run Γ (fun _ => nat) scrutinee n →
      Derives run Γ (fun γ => C γ 0) zero x →
      Derives run (Γ.keep fun _ => nat) (fun p => C p.1 (Nat.succ p.2)) succ
        (fun p => y p.1 p.2) →
      Derives run Γ (fun γ => C γ (n γ))
        (.case scrutinee (.alt 0 zero (.alt 1 succ .noalt)))
        (fun γ => Nat.rec (motive := fun m => (C γ m).carrier) (x γ) (fun m _ => y γ m) (n γ))
  | natRec {Γ : Context} {C : Nat → SemType.{1}} {x : (C 0).carrier}
      {y : (m : Nat) → (C m).carrier → (C (m + 1)).carrier} {name zero succ} :
      run.globals name = some (natRecBody name zero succ) →
      Derives run (Context.empty.keep fun _ => nat) (fun _ => C 0) zero (fun _ => x) →
      Derives run (((Context.empty.keep fun _ => nat).keep fun _ => nat).keep
          fun p => C p.2) (fun p => C (Nat.succ p.1.2)) succ (fun p => y p.1.2 p.2) →
      Derives run Γ (fun _ => pi run nat C) (.glob name)
        (fun _ n => Nat.rec (motive := fun m => (C m).carrier) x y n)
  | proof {Γ : Context} {P : Γ.Env → Prop} (h : ∀ γ, P γ) :
      Derives run Γ (fun γ => erasedProof (P γ)) .unit (fun γ => ⟨h γ⟩)
  | transport {Γ : Context} {Point : Type} {a b : Γ.Env → Point}
      {C : (γ : Γ.Env) → (y : Point) → a γ = y → SemType.{1}}
      {x : (γ : Γ.Env) → (C γ (a γ) rfl).carrier} {base} :
      Derives run Γ (fun γ => C γ (a γ) rfl) base x →
      (h : ∀ γ, a γ = b γ) →
      Derives run Γ (fun γ => C γ (b γ) (h γ)) (.jay base)
        (fun γ => Eq.rec (motive := fun y p => (C γ y p).carrier) (x γ) (h γ))
  | abort {Γ : Context} {A : Γ.Env → SemType.{1}} (h : Γ.Env → False) :
      Derives run Γ A .trap (fun γ => (h γ).elim)
  | quotMk {Γ : Context} {A : Γ.Env → SemType.{1}}
      {r : (γ : Γ.Env) → (A γ).carrier → (A γ).carrier → Prop}
      {a : (γ : Γ.Env) → (A γ).carrier} {e} :
      Derives run Γ A e a →
      Derives run Γ (fun γ => quot (A γ) (r γ)) e (fun γ => Quot.mk (r γ) (a γ))
  | quotLift {Γ : Context} {A B : Γ.Env → SemType.{1}}
      {r : (γ : Γ.Env) → (A γ).carrier → (A γ).carrier → Prop}
      {f : (γ : Γ.Env) → (A γ).carrier → (B γ).carrier} {x : (γ : Γ.Env) → Quot (r γ)}
      {function argument} (respects : ∀ γ a b, r γ a b → f γ a = f γ b) :
      Derives run Γ (fun γ => pi run (A γ) fun _ => B γ) function f →
      Derives run Γ (fun γ => quot (A γ) (r γ)) argument x →
      Derives run Γ B (.app function argument)
        (fun γ => Quot.lift (f γ) (respects γ) (x γ))
  | global {Γ : Context} {A : SemType.{1}} {a : A.carrier} {name body} :
      run.globals name = some body →
      Derives run Context.empty (fun _ => A) body (fun _ => a) →
      Derives run Γ (fun _ => A) (.glob name) (fun _ => a)

/-- the compiled primitive recursion realises recursion on the natural
numbers, given realisers of its two branches. -/
theorem realises_natRec {run : Runtime} {C : Nat → SemType.{1}} {x : (C 0).carrier}
    {y : (m : Nat) → (C m).carrier → (C (m + 1)).carrier} {name zero succ}
    (defined : run.globals name = some (natRecBody name zero succ))
    (onZero : ∀ value n, value = natV n →
      Realises run (.pair value .nil) zero (C 0) x)
    (onSucc : ∀ m previous (r : (C m).carrier), (C m).real previous r →
      Realises run (.pair previous (.pair (natV m) (.pair (natV (m + 1)) .nil))) succ
        (C (m + 1)) (y m r))
    (env : Val) :
    Realises run env (.glob name) (pi run nat C)
      (fun n => Nat.rec (motive := fun m => (C m).carrier) x y n) := by
  have body : ∀ n, Realises run (.pair (natV n) .nil)
      (.case (.var 0)
        (.alt 0 zero (.alt 1 (.letE (.app (.glob name) (.var 0)) succ) .noalt)))
      (C n) (Nat.rec (motive := fun m => (C m).carrier) x y n) := by
    intro n
    induction n with
    | zero =>
        intro _ _ _ ran
        cases ran with
        | caseCon scrutinee chosen branch =>
            cases scrutinee with
            | var found =>
                cases found
                simp [Expr.select] at chosen
                subst chosen
                exact onZero _ 0 rfl _ _ _ branch
        | caseLit scrutinee _ _ =>
            cases scrutinee with
            | var found => cases found
    | succ m ih =>
        intro _ _ _ ran
        cases ran with
        | caseCon scrutinee chosen branch =>
            cases scrutinee with
            | var found =>
                cases found
                simp [Expr.select] at chosen
                subst chosen
                cases branch with
                | letE bound rest =>
                    cases bound with
                    | app function argument called =>
                        cases function with
                        | glob look closure =>
                            rw [defined] at look; cases look
                            cases closure
                            cases argument with
                            | var found =>
                                cases found
                                exact onSucc m _ _ (ih _ _ _ called) _ _ _ rest
        | caseLit scrutinee _ _ =>
            cases scrutinee with
            | var found => cases found
  apply realises_global defined
  intro _ _ _ ran
  cases ran
  refine ⟨.nil, _, rfl, fun n argument good => ?_⟩
  cases good
  exact body n

/-- **the fundamental theorem.** every derivable expression is realised by its
denotation in every environment which realises the context. -/
theorem Derives.sound {run Γ A e t} (derivation : Derives run Γ A e t) :
    ∀ env γ, Γ.real env γ → Realises run env e (A γ) (t γ) := by
  induction derivation with
  | var found =>
      intro env γ good
      obtain ⟨value, looked, real⟩ := found.sound env γ good
      exact realises_var looked real
  | lam _ ih =>
      intro env γ good
      exact realises_lam fun a argument real =>
        ih (.pair argument env) ⟨γ, a⟩ ⟨_, _, rfl, real, good⟩
  | app _ _ ihFunction ihArgument =>
      intro env γ good
      exact realises_app (ihFunction env γ good) (ihArgument env γ good)
  | lam0 _ ih =>
      intro env γ good
      exact realises_lam0 fun a => ih env ⟨γ, a⟩ good
  | app0 _ a ih =>
      intro env γ good
      exact realises_app0 (ih env γ good) (a γ)
  | letE _ _ ihBound ihBody =>
      intro env γ good _ _ _ ran
      cases ran with
      | letE bound body =>
          exact ihBody (.pair _ env) ⟨γ, _⟩ ⟨_, _, rfl, ihBound env γ good _ _ _ bound, good⟩
            _ _ _ body
  | truth b => intro env γ _; exact realises_bool b
  | cond _ _ _ ihTest ihNo ihYes =>
      intro env γ good
      exact realises_if (ihTest env γ good) (ihNo env γ good) (ihYes env γ good)
  | zero => intro env γ _; exact realises_zero
  | succ _ ih => intro env γ good; exact realises_succ (ih env γ good)
  | natCase _ _ _ ihTest ihZero ihSucc =>
      intro env γ good
      exact realises_natCase (ihTest env γ good) (ihZero env γ good)
        fun m value same => ihSucc (.pair value env) ⟨γ, m⟩ ⟨_, _, rfl, same, good⟩
  | natRec defined _ _ ihZero ihSucc =>
      intro env γ _
      refine realises_natRec defined (fun value n same => ?_) (fun m previous r real => ?_) env
      · exact ihZero _ ⟨(), n⟩ ⟨_, _, rfl, same, trivial⟩
      · exact ihSucc _ ⟨⟨⟨(), m + 1⟩, m⟩, r⟩
          ⟨_, _, rfl, real, _, _, rfl, rfl, _, _, rfl, rfl, trivial⟩
  | proof h => intro env γ _ _ _ _ _; exact trivial
  | transport _ h ih =>
      intro env γ good
      exact realises_transport (ih env γ good) (h γ)
  | abort h => intro env γ _; exact (h γ).elim
  | quotMk _ ih => intro env γ good; exact realises_quot_mk (ih env γ good)
  | quotLift respects _ _ ihFunction ihArgument =>
      intro env γ good
      exact realises_quot_lift (respects γ) (ihFunction env γ good) (ihArgument env γ good)
  | global defined _ ih =>
      intro env γ _
      exact realises_global defined (ih .nil () trivial)

/-- **run facts of derivable programs.** let the closed boolean `e` have, for
every depth, a derivation of its unrolling with denotation `t k`. if the
compiled run of `e` returns true with `u` partial unfoldings, then `t k` is
true at every depth `k ≥ u`. no realisation hypothesis is assumed. -/
theorem run_fact_derived {program : Program} (formed : program.WellFormed) {e s u}
    {t : Nat → Bool}
    (typed : ∀ k, Derives (program.target k false) Context.empty (fun _ => bool)
      (e.unroll fun _ => k) (fun _ => t k))
    (ran : Eval program.source .nil e s u (.con 1 .nil)) :
    ∀ k, u ≤ k → t k = true :=
  fun k deep => run_fact_sound formed ran deep ((typed k).sound .nil () trivial)

end LambdaP
