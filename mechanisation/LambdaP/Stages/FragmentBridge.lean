/-
author: Walter Linhares
created: 2026-12-26
modified: 2026-12-26
-/

import LambdaP.Stages.OmegaModel

/-!
# an interface for restricting an interpretation to the fragment

this is an interface for the typed fragment, not a set model of the whole calculus. the evaluation
laws are the laws that a standard interpretation must supply after choosing its bijections. the
coverage law says that every tuple of standard values is represented by an environment.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.LazyNat

/-- fragment denotations and the laws needed to compare them with standard evaluation. -/
structure FragmentSemantics (T : Ctx → Form → Prop) where
  /-- environments for fragment contexts. -/
  Env : List Kind → Type
  /-- the values assigned to variables. -/
  values : ∀ {Γ}, Env Γ → Values Γ
  /-- every assignment of values has an environment. -/
  covers : ∀ {Γ} (ρ : Values Γ), ∃ e, values e = ρ
  /-- the values of the two constants. -/
  constants : Interpretation
  /-- denotation at a fragment context and environment. -/
  denote : ∀ {Γ k}, Env Γ → Term Γ k → k.set
  /-- variables read the corresponding value from the environment. -/
  var : ∀ {Γ k} (e : Env Γ) (i : Nat) (h : Γ[i]? = some k),
    denote e (.var i h) = values e i k h
  /-- the unit constructor denotes the unit value. -/
  star : ∀ {Γ} (e : Env Γ), denote e .star = ()
  /-- the first boolean constructor denotes true. -/
  yes : ∀ {Γ} (e : Env Γ), denote e .yes = true
  /-- the second boolean constructor denotes false. -/
  no : ∀ {Γ} (e : Env Γ), denote e .no = false
  /-- zero denotes zero. -/
  zero : ∀ {Γ} (e : Env Γ), denote e .zero = (0 : Nat)
  /-- successor denotes successor. -/
  succ : ∀ {Γ} (e : Env Γ) (n : Term Γ .nat),
    denote e (.succ n) = Nat.succ (denote e n)
  /-- the zero thunked number denotes the zero of the initial algebra. -/
  lz : ∀ {Γ} (e : Env Γ), denote e .lz = Lazy.lz
  /-- the successor thunked number denotes the algebra constructor. -/
  ls : ∀ {Γ} (e : Env Γ) (g : Term Γ .thunk),
    denote e (.ls g) = Lazy.ls (denote e g)
  /-- application of a thunk denotes function application. -/
  force : ∀ {Γ} (e : Env Γ) (g : Term Γ .thunk) (u : Term Γ .unit),
    denote e (.force g u) = denote e g (denote e u)
  /-- the partial constant denotes the chosen thunk. -/
  nonstandard : ∀ {Γ} (e : Env Γ), denote e .nonstandard = constants.thunk
  /-- the test denotes the chosen function. -/
  test : ∀ {Γ} (e : Env Γ) (n : Term Γ .nat) (a : Term Γ .lazy),
    denote e (.test n a) = constants.holds (denote e n) (denote e a)
  /-- conversion is interpreted by equality. -/
  equal : ∀ {Γ k} (a b : Term Γ k),
    T (Γ.map Kind.type) (.equal a.tm b.tm k.type) → ∀ e, denote e a = denote e b
  /-- an inhabited identity type has equal endpoints. -/
  proof : ∀ {Γ k} (a b : Term Γ k) {p : Tm},
    T (Γ.map Kind.type) (.typed p (.id k.type a.tm b.tm)) → ∀ e, denote e a = denote e b

/-- the denotation of each fragment term agrees with its standard evaluation. -/
theorem FragmentSemantics.eval {T : Ctx → Form → Prop} (M : FragmentSemantics T)
    {Γ : List Kind} {k : Kind} (e : M.Env Γ) (t : Term Γ k) :
    M.denote e t = t.eval M.constants (M.values e) := by
  induction t with
  | var i h => exact M.var e i h
  | star => exact M.star e
  | yes => exact M.yes e
  | no => exact M.no e
  | zero => exact M.zero e
  | succ n ih => rw [M.succ, ih]; rfl
  | lz => exact M.lz e
  | ls g ih => rw [M.ls, ih]; rfl
  | force g u ihg ihu => rw [M.force, ihg, ihu]; rfl
  | nonstandard => exact M.nonstandard e
  | test n a ihn iha => rw [M.test, ihn, iha]; rfl

/-- a fragment interface validates the theory in the standard sets. -/
theorem FragmentSemantics.validates {T : Ctx → Form → Prop} (M : FragmentSemantics T) :
    M.constants.Validates T := by
  constructor
  · intro Γ k a b h ρ
    obtain ⟨e, he⟩ := M.covers ρ
    have eq := M.equal a b h e
    rw [M.eval e a, M.eval e b, he] at eq
    exact eq
  · intro Γ k a b p h ρ
    obtain ⟨e, he⟩ := M.covers ρ
    have eq := M.proof a b h e
    rw [M.eval e a, M.eval e b, he] at eq
    exact eq

/-- the union admits no fragment interface with these standard laws. -/
theorem no_fragment_semantics : ¬ Nonempty (FragmentSemantics Union) := by
  rintro ⟨M⟩
  exact no_standard ⟨M.constants, M.validates⟩

/-- each finite part admits the fragment interface. this is not a whole-calculus model. -/
theorem finite_fragment_semantics (N : Nat) :
    Nonempty (FragmentSemantics (Judge strict base (omega N))) := by
  obtain ⟨I, valid⟩ := finite_standard N
  exact ⟨{
    Env := Values
    values := id
    covers := fun ρ => ⟨ρ, rfl⟩
    constants := I
    denote := fun ρ t => t.eval I ρ
    var := fun _ _ _ => rfl
    star := fun _ => rfl
    yes := fun _ => rfl
    no := fun _ => rfl
    zero := fun _ => rfl
    succ := fun _ _ => rfl
    lz := fun _ => rfl
    ls := fun _ _ => rfl
    force := fun _ _ _ => rfl
    nonstandard := fun _ => rfl
    test := fun _ _ _ => rfl
    equal := fun a b h ρ => valid.equal a b h ρ
    proof := by
      intro Γ k a b p h ρ
      exact valid.proof a b h ρ
  }⟩

end LambdaP.Full.Stages.LazyNat
