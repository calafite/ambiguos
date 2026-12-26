/-
author: Walter Linhares
created: 2026-12-26
modified: 2026-12-26
-/

import LambdaP.Stages.FragmentBridge

/-!
# set interpretations of the whole calculus

a set interpretation gives a set of environments for each context, a family of sets over the
environments for each type, and an element of the family for each typed term. it respects
substitution, convertible terms have one element, and the two sides of a proved identity have one
element. nothing is asked of a context or a type which is not formed.

the theorem says that no such thing exists for the union of `Omega`, so each law which is not asked
for makes it stronger. in particular the products are not asked to be functions, and no equation of
a universe or of a family is listed: what the proof needs follows from substitution and conversion.
-/

set_option autoImplicit false

universe u

namespace LambdaP.Full.Stages.LazyNat

open LambdaP.Full.PlainExamples
open LambdaP.Full.Stages.Tight (natType zero succ numeral)

/-- the contexts whose types are typed in a theory. -/
inductive Contexts (T : Ctx → Form → Prop) : Ctx → Prop where
  | nil : Contexts T []
  | cons {Γ : Ctx} {A : Tm} {i : Nat} : Contexts T Γ → T Γ (.typed A (.sort i)) →
      Contexts T (A :: Γ)

/-- a substitution whose terms have the types of a context. -/
def Carries (T : Ctx → Form → Prop) (σ : Sub) (Γ Δ : Ctx) : Prop :=
  ∀ (n : Nat) (A : Tm), Lookup Γ n A → T Δ (.typed (σ n) (A.subst σ))

/-- the substitution which forgets the newest variable. -/
abbrev forget : Sub := fun n => .var (n + 1)

/-- **a set interpretation of a theory.** types over an environment are sets and terms are elements
of them. an element does not depend on the derivation, because derivations are propositions. two
elements of sets which are only provably the same are compared by heterogeneous equality. -/
structure SetModel (T : Ctx → Form → Prop) where
  /-- the environments of a context. -/
  Env : Ctx → Type u
  /-- the set of a type at an environment. -/
  El : ∀ (Γ : Ctx), Tm → Env Γ → Type u
  /-- the element of a typed term at an environment. -/
  tm : ∀ {Γ : Ctx} {t A : Tm}, Contexts T Γ → T Γ (.typed t A) → ∀ e : Env Γ, El Γ A e
  /-- the environment of the empty context. -/
  nil : Env []
  /-- the empty context has one environment. -/
  nil_unique : ∀ e : Env [], e = nil
  /-- an environment and an element of a type give an environment of the longer context. -/
  ext : ∀ {Γ : Ctx} {A : Tm} (e : Env Γ), El Γ A e → Env (A :: Γ)
  /-- the environment which a substitution makes from an environment. -/
  pull : ∀ {Γ Δ : Ctx} (σ : Sub), Carries T σ Γ Δ → Env Δ → Env Γ
  /-- the newest variable is the newest element. -/
  newest : ∀ {Γ : Ctx} {A : Tm} (c : Contexts T (A :: Γ)) (d : T (A :: Γ) (.typed (.var 0) A.shift))
    (e : Env Γ) (a : El Γ A e), HEq (tm c d (ext e a)) a
  /-- forgetting the newest variable gives the shorter environment. -/
  older : ∀ {Γ : Ctx} {A : Tm}, Contexts T (A :: Γ) → ∀ (h : Carries T forget Γ (A :: Γ))
    (e : Env Γ) (a : El Γ A e), pull forget h (ext e a) = e
  /-- the environment of a substitution is made of the elements of its terms. -/
  pairs : ∀ {Γ Δ : Ctx} {A : Tm} {σ : Sub}, Contexts T (A :: Γ) → ∀ (c : Contexts T Δ)
    (h : Carries T σ (A :: Γ) Δ) (h' : Carries T (fun n => σ (n + 1)) Γ Δ)
    (d : T Δ (.typed (σ 0) (A.subst fun n => σ (n + 1)))) (e : Env Δ)
    (a : El Γ A (pull (fun n => σ (n + 1)) h' e)), HEq a (tm c d e) →
    pull σ h e = ext (pull (fun n => σ (n + 1)) h' e) a
  /-- the set of a type after a substitution. -/
  type_subst : ∀ {Γ Δ : Ctx} {σ : Sub} {A : Tm} {i : Nat}, Contexts T Γ → Contexts T Δ →
    ∀ (h : Carries T σ Γ Δ), T Γ (.typed A (.sort i)) → ∀ e : Env Δ,
    El Δ (A.subst σ) e = El Γ A (pull σ h e)
  /-- the element of a term after a substitution. -/
  term_subst : ∀ {Γ Δ : Ctx} {σ : Sub} {t A : Tm} (c : Contexts T Γ) (c' : Contexts T Δ)
    (h : Carries T σ Γ Δ) (d : T Γ (.typed t A)) (d' : T Δ (.typed (t.subst σ) (A.subst σ)))
    (e : Env Δ), HEq (tm c' d' e) (tm c d (pull σ h e))
  /-- convertible terms have one element. -/
  equal : ∀ {Γ : Ctx} {t t' A : Tm} (c : Contexts T Γ), T Γ (.equal t t' A) →
    ∀ (d : T Γ (.typed t A)) (d' : T Γ (.typed t' A)) (e : Env Γ), tm c d e = tm c d' e
  /-- identity is equality: the sides of a proved identity have one element. -/
  identity : ∀ {Γ : Ctx} {p x y A : Tm} (c : Contexts T Γ), T Γ (.typed p (.id A x y)) →
    ∀ (d : T Γ (.typed x A)) (d' : T Γ (.typed y A)) (e : Env Γ), tm c d e = tm c d' e

/-- the standard types of thm:omega: the numbers are the natural numbers, the booleans have two
distinct constructors, the unit type has one element, and the thunked numbers are the initial
algebra. a constructor is read at the environment which holds its argument. -/
structure SetModel.Standard {T : Ctx → Form → Prop} (M : SetModel.{u} T) where
  /-- the number of an element. -/
  nat : M.El [] natType M.nil → Nat
  /-- different elements have different numbers. -/
  nat_injective : ∀ x y, nat x = nat y → x = y
  /-- every number has an element. -/
  nat_surjective : ∀ n, ∃ x, nat x = n
  /-- zero is zero. -/
  nat_zero : ∀ c (d : T [] (.typed zero natType)), nat (M.tm c d M.nil) = 0
  /-- successor is successor. -/
  nat_succ : ∀ c (d : T [natType] (.typed (succ (.var 0)) natType)) x y,
    HEq y (M.tm c d (M.ext M.nil x)) → nat y = nat x + 1
  /-- the two booleans are distinct. -/
  bool_distinct : ∀ c (d : T [] (.typed truth boolType)) (d' : T [] (.typed falsity boolType)),
    M.tm c d M.nil ≠ M.tm c d' M.nil
  /-- the unit type has one element. -/
  unit_unique : ∀ x y : M.El [] unitType M.nil, x = y
  /-- the thunked number of an element. -/
  lazy : M.El [] lazyType M.nil → Lazy
  /-- different elements have different thunked numbers. -/
  lazy_injective : ∀ x y, lazy x = lazy y → x = y
  /-- every thunked number has an element. -/
  lazy_surjective : ∀ a, ∃ x, lazy x = a
  /-- the first constructor is the point of the algebra. -/
  lazy_lz : ∀ c (d : T [] (.typed lz lazyType)), lazy (M.tm c d M.nil) = .lz
  /-- the second constructor takes the function whose value is the thunk applied to the unit. -/
  lazy_ls : ∀ c (d : T [thunkType] (.typed (ls (.var 0)) lazyType))
    (f : T [thunkType] (.typed (.app true (.var 0) star) lazyType)) g y z,
    HEq y (M.tm c d (M.ext M.nil g)) → HEq z (M.tm c f (M.ext M.nil g)) →
    lazy y = .ls fun _ => lazy z

/-- every fragment kind is a type in every context. -/
theorem Kind.form (k : Kind) (Γ : Ctx) : Union Γ (.typed k.type (.sort 0)) := by
  refine ⟨0, ?_⟩
  have f := families_in (omega 0)
  cases k with
  | unit => exact (f.unit_form Γ).source rfl
  | bool => exact (f.bool_form Γ).source rfl
  | nat => exact (f.numbers.type Γ).source rfl
  | lazy => exact (f.lazy_form Γ).source rfl
  | thunk => exact (f.thunk_form Γ).source rfl

/-- every fragment context is formed. -/
theorem Kind.context (Γ : List Kind) : Contexts Union (Γ.map Kind.type) := by
  induction Γ with
  | nil => exact .nil
  | cons k Γ ih => exact .cons ih (k.form _)

/-- a substitution from the empty context carries all its variables. -/
theorem carries_nil (σ : Sub) (Δ : Ctx) : Carries Union σ [] Δ := by
  intro n A found
  cases found

/-- each fragment type has the same carrier in a formed context as in the empty context. -/
theorem SetModel.kind_type (M : SetModel.{u} Union) (k : Kind) {Γ : Ctx}
    (c : Contexts Union Γ) (e : M.Env Γ) : M.El Γ k.type e = M.El [] k.type M.nil := by
  have eq := M.type_subst (Γ := []) (Δ := Γ) (σ := blank) .nil c (carries_nil blank Γ)
    (k.form []) e
  rw [k.type_subst, M.nil_unique (M.pull blank (carries_nil blank Γ) e)] at eq
  exact eq

/-- move an element of a fragment type to the carrier over the empty context. -/
noncomputable def SetModel.atNil (M : SetModel.{u} Union) (k : Kind) {Γ : Ctx}
    (c : Contexts Union Γ) (e : M.Env Γ) (x : M.El Γ k.type e) : M.El [] k.type M.nil :=
  cast (M.kind_type k c e) x

/-- move a closed-carrier element into the carrier over a formed context. -/
noncomputable def SetModel.fromNil (M : SetModel.{u} Union) (k : Kind) {Γ : Ctx}
    (c : Contexts Union Γ) (e : M.Env Γ) (x : M.El [] k.type M.nil) : M.El Γ k.type e :=
  cast (M.kind_type k c e).symm x

/-- moving an element from the closed carrier and back leaves it unchanged. -/
theorem SetModel.atNil_fromNil (M : SetModel.{u} Union) (k : Kind) {Γ : Ctx}
    (c : Contexts Union Γ) (e : M.Env Γ) (x : M.El [] k.type M.nil) :
    M.atNil k c e (M.fromNil k c e x) = x :=
  eq_of_heq (HEq.trans (cast_heq _ _) (cast_heq _ _))

/-- read a closed element in the standard set of its kind. -/
noncomputable def SetModel.Standard.read {M : SetModel.{u} Union} (h : M.Standard)
    (k : Kind) : M.El [] k.type M.nil → k.set := by
  classical
  cases k with
  | unit => exact fun _ => ()
  | bool =>
    exact fun x => decide (x = M.tm .nil ⟨0, (Term.yes : Term [] .bool).typed 0⟩ M.nil)
  | nat => exact h.nat
  | lazy => exact h.lazy
  | thunk =>
    intro g _
    let t : Term [.thunk] .lazy := .force (.var 0 rfl) .star
    let e := M.ext M.nil g
    exact h.lazy (M.atNil .lazy (Kind.context [.thunk]) e
      (M.tm (Kind.context [.thunk]) ⟨0, t.typed 0⟩ e))

/-- heterogeneous equal elements have the same image in the closed carrier. -/
theorem SetModel.atNil_eq_of_heq (M : SetModel.{u} Union) (k : Kind) {Γ Δ : Ctx}
    (c : Contexts Union Γ) (c' : Contexts Union Δ) (e : M.Env Γ) (e' : M.Env Δ)
    (x : M.El Γ k.type e) (y : M.El Δ k.type e') (same : HEq x y) :
    M.atNil k c e x = M.atNil k c' e' y := by
  apply eq_of_heq
  exact HEq.trans (cast_heq _ _) (HEq.trans same (HEq.symm (cast_heq _ _)))

/-- moving an element already over the empty context does not change it. -/
theorem SetModel.atNil_self (M : SetModel.{u} Union) (k : Kind)
    (x : M.El [] k.type M.nil) : M.atNil k .nil M.nil x = x := by
  unfold atNil
  exact cast_eq _ x

/-- elements whose closed-carrier images agree are heterogeneously equal. -/
theorem SetModel.heq_of_atNil_eq (M : SetModel.{u} Union) (k : Kind) {Γ Δ : Ctx}
    (c : Contexts Union Γ) (c' : Contexts Union Δ) (e : M.Env Γ) (e' : M.Env Δ)
    (x : M.El Γ k.type e) (y : M.El Δ k.type e')
    (same : M.atNil k c e x = M.atNil k c' e' y) : HEq x y := by
  exact HEq.trans (HEq.symm (cast_heq _ _)) (HEq.trans (heq_of_eq same) (cast_heq _ _))

/-- read a typed term in a formed context. -/
noncomputable def SetModel.Standard.value {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : Ctx} {k : Kind} {t : Tm} (c : Contexts Union Γ) (d : Union Γ (.typed t k.type))
    (e : M.Env Γ) : k.set := h.read k (M.atNil k c e (M.tm c d e))

/-- heterogeneous equality of term elements gives the same standard value. -/
theorem SetModel.Standard.value_heq {M : SetModel.{u} Union} (h : M.Standard)
    {Γ Δ : Ctx} {k : Kind} {t s : Tm} (c : Contexts Union Γ) (c' : Contexts Union Δ)
    (d : Union Γ (.typed t k.type)) (d' : Union Δ (.typed s k.type))
    (e : M.Env Γ) (e' : M.Env Δ) (same : HEq (M.tm c d e) (M.tm c' d' e')) :
    h.value c d e = h.value c' d' e' := by
  unfold value
  rw [M.atNil_eq_of_heq k c c' e e' _ _ same]

/-- substitution preserves the standard value of a fragment-typed term. -/
theorem SetModel.Standard.value_subst {M : SetModel.{u} Union} (h : M.Standard)
    {Γ Δ : Ctx} {k : Kind} {t : Tm} {σ : Sub} (c : Contexts Union Γ)
    (c' : Contexts Union Δ) (carried : Carries Union σ Γ Δ)
    (d : Union Γ (.typed t k.type)) (e : M.Env Δ)
    (d' : Union Δ (.typed (t.subst σ) k.type)) :
    h.value c' d' e = h.value c d (M.pull σ carried e) := by
  apply h.value_heq c' c d' d e (M.pull σ carried e)
  cases k <;> exact M.term_subst c c' carried d d' e

/-- a closed term has the same standard value in every formed context. -/
theorem SetModel.Standard.value_closed {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : Ctx} {k : Kind} {t : Tm} (c : Contexts Union Γ) (e : M.Env Γ)
    (d : Union [] (.typed t k.type)) (d' : Union Γ (.typed t k.type))
    (closed : t.subst blank = t) : h.value c d' e = h.value .nil d M.nil := by
  have d'' : Union Γ (.typed (t.subst blank) k.type) := by rwa [closed]
  have eq := h.value_subst .nil c (carries_nil blank Γ) d e d''
  have eq' : h.value c d' e = h.value .nil d (M.pull blank (carries_nil blank Γ) e) := by
    simpa only [closed] using eq
  rw [M.nil_unique (M.pull blank (carries_nil blank Γ) e)] at eq'
  exact eq'

/-- a typed term supplies a substitution for a one-variable fragment context. -/
theorem carries_one {Γ : Ctx} {k : Kind} {t : Tm} (d : Union Γ (.typed t k.type)) :
    Carries Union (Sub.cons t blank) [k.type] Γ := by
  intro n A found
  cases found with
  | here => cases k <;> exact d
  | there found => cases found

/-- two typed terms supply a substitution for a two-variable fragment context. -/
theorem carries_two {Γ : Ctx} {k l : Kind} {t s : Tm}
    (dt : Union Γ (.typed t k.type)) (ds : Union Γ (.typed s l.type)) :
    Carries Union (Sub.cons t (Sub.cons s blank)) [k.type, l.type] Γ := by
  intro n A found
  cases found with
  | here => cases k <;> exact dt
  | there found =>
    cases found with
    | here => cases l <;> exact ds
    | there found => cases found

/-- forgetting the newest variable carries a fragment context. -/
theorem carries_forget (Γ : List Kind) (A : Tm) :
    Carries Union forget (Γ.map Kind.type) (A :: Γ.map Kind.type) := by
  intro n B found
  obtain ⟨k, _, rfl⟩ := lookup_kind found
  cases k <;> exact ⟨0, .var (.there found)⟩

/-- extending equal environments with heterogeneously equal elements gives equal environments. -/
theorem SetModel.ext_heq (M : SetModel.{u} Union) {Γ : Ctx} {A : Tm} {e e' : M.Env Γ}
    (eq : e = e') {a : M.El Γ A e} {a' : M.El Γ A e'} (same : HEq a a') :
    M.ext e a = M.ext e' a' := by
  cases eq
  cases eq_of_heq same
  rfl

/-- a one-variable substitution pulls an environment to the corresponding extension. -/
theorem SetModel.pull_one (M : SetModel.{u} Union) {Γ : Ctx} {k : Kind} {t : Tm}
    (c : Contexts Union Γ) (d : Union Γ (.typed t k.type)) (e : M.Env Γ) :
    M.pull (Sub.cons t blank) (carries_one d) e = M.ext M.nil (M.atNil k c e (M.tm c d e)) := by
  let tail : Sub := fun n => (Sub.cons t blank) (n + 1)
  let tailCarries : Carries Union tail [] Γ := carries_nil tail Γ
  let e0 := M.pull tail tailCarries e
  have enil : e0 = M.nil := M.nil_unique e0
  let v := M.atNil k c e (M.tm c d e)
  let a : M.El [] k.type e0 := cast (congrArg (M.El [] k.type) enil.symm) v
  have av : HEq a v := cast_heq _ _
  have ax : HEq a (M.tm c d e) := HEq.trans av (cast_heq _ _)
  have d0 : Union Γ (.typed ((Sub.cons t blank) 0)
      (k.type.subst fun n => (Sub.cons t blank) (n + 1))) := by
    cases k <;> exact d
  have dx : HEq (M.tm c d e) (M.tm c d0 e) := by cases k <;> exact HEq.rfl
  have pair := M.pairs (Γ := []) (A := k.type) (σ := Sub.cons t blank)
    (Kind.context [k]) c (carries_one d) tailCarries d0 e a (HEq.trans ax dx)
  exact pair.trans (M.ext_heq enil av)

/-- substitutions with the same tail and equal first elements pull to the same environment. -/
theorem SetModel.pull_cons_eq (M : SetModel.{u} Union) {Γ Δ : Ctx} {k : Kind} {t s : Tm}
    {σ : Sub} (c : Contexts Union Γ) (c' : Contexts Union Δ)
    (cs : Contexts Union (k.type :: Γ)) (tail : Carries Union σ Γ Δ)
    (ht : Carries Union (Sub.cons t σ) (k.type :: Γ) Δ)
    (hs : Carries Union (Sub.cons s σ) (k.type :: Γ) Δ)
    (dt : Union Δ (.typed t k.type)) (ds : Union Δ (.typed s k.type)) (e : M.Env Δ)
    (same : HEq (M.tm c' dt e) (M.tm c' ds e)) :
    M.pull (Sub.cons t σ) ht e = M.pull (Sub.cons s σ) hs e := by
  let e0 := M.pull σ tail e
  let v := M.atNil k c' e (M.tm c' dt e)
  let a : M.El Γ k.type e0 := cast (M.kind_type k c e0).symm v
  have ax : HEq a (M.tm c' dt e) := HEq.trans (cast_heq _ _) (cast_heq _ _)
  have dt0 : Union Δ (.typed ((Sub.cons t σ) 0)
      (k.type.subst fun n => (Sub.cons t σ) (n + 1))) := by cases k <;> exact dt
  have ds0 : Union Δ (.typed ((Sub.cons s σ) 0)
      (k.type.subst fun n => (Sub.cons s σ) (n + 1))) := by cases k <;> exact ds
  have et : HEq (M.tm c' dt e) (M.tm c' dt0 e) := by cases k <;> exact HEq.rfl
  have es : HEq (M.tm c' ds e) (M.tm c' ds0 e) := by cases k <;> exact HEq.rfl
  have pt := M.pairs cs c' ht tail dt0 e a (HEq.trans ax et)
  have ps := M.pairs cs c' hs tail ds0 e a (HEq.trans ax (HEq.trans same es))
  exact pt.trans ps.symm

/-- a two-variable substitution pulls to two successive extensions. -/
theorem SetModel.pull_two (M : SetModel.{u} Union) {Γ : Ctx} {k l : Kind} {t s : Tm}
    (c : Contexts Union Γ) (dt : Union Γ (.typed t k.type))
    (ds : Union Γ (.typed s l.type)) (e : M.Env Γ) :
    let x := M.atNil l c e (M.tm c ds e)
    let y := M.atNil k c e (M.tm c dt e)
    let e0 := M.ext M.nil x
    M.pull (Sub.cons t (Sub.cons s blank)) (carries_two dt ds) e =
      M.ext e0 (M.fromNil k (Kind.context [l]) e0 y) := by
  dsimp only
  let tail := Sub.cons s blank
  let e0 := M.pull tail (carries_one ds) e
  let y := M.atNil k c e (M.tm c dt e)
  let a := M.fromNil k (Kind.context [l]) e0 y
  have ax : HEq a (M.tm c dt e) := HEq.trans (cast_heq _ _) (cast_heq _ _)
  have dt0 : Union Γ (.typed ((Sub.cons t tail) 0)
      (k.type.subst fun n => (Sub.cons t tail) (n + 1))) := by cases k <;> exact dt
  have et : HEq (M.tm c dt e) (M.tm c dt0 e) := by cases k <;> exact HEq.rfl
  have pair := M.pairs (Kind.context [k, l]) c (carries_two dt ds) (carries_one ds)
    dt0 e a (HEq.trans ax et)
  have env := M.pull_one c ds e
  have elements : HEq a (M.fromNil k (Kind.context [l])
      (M.ext M.nil (M.atNil l c e (M.tm c ds e))) y) :=
    HEq.trans (cast_heq _ _) (HEq.symm (cast_heq _ _))
  exact pair.trans (M.ext_heq env elements)

/-- the standard value of a term of the fragment. -/
noncomputable def SetModel.Standard.fragmentValue {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} {k : Kind} (e : M.Env (Γ.map Kind.type)) (t : Term Γ k) : k.set :=
  h.value (Kind.context Γ) ⟨0, t.typed 0⟩ e

/-- the fragment value of successor is the successor of its value. -/
theorem SetModel.Standard.fragment_succ {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) (n : Term Γ .nat) :
    h.fragmentValue e (.succ n) = Nat.succ (h.fragmentValue e n) := by
  let t : Term [.nat] .nat := .succ (.var 0 rfl)
  let d : Union (Γ.map Kind.type) (.typed n.tm natType) := ⟨0, n.typed 0⟩
  let d0 : Union [natType] (.typed t.tm natType) := ⟨0, t.typed 0⟩
  let c := Kind.context Γ
  let x := M.atNil .nat c e (M.tm c d e)
  have same := h.value_subst (k := .nat) (Kind.context [.nat]) c (carries_one d) d0 e
    (show Union (Γ.map Kind.type) (.typed (t.tm.subst (Sub.cons n.tm blank)) natType) from
      ⟨0, (Term.succ n).typed 0⟩)
  change h.fragmentValue e (.succ n) = h.value (k := .nat) (Kind.context [.nat]) d0
    (M.pull (Sub.cons n.tm blank) (carries_one d) e) at same
  rw [M.pull_one c d e] at same
  rw [same]
  change h.nat (M.atNil .nat (Kind.context [.nat]) (M.ext M.nil x)
    (M.tm (Kind.context [.nat]) d0 (M.ext M.nil x))) = h.nat x + 1
  exact h.nat_succ (Kind.context [.nat]) d0 x _ (cast_heq _ _)

/-- a closed fragment term has the same value in every fragment context. -/
theorem SetModel.Standard.fragment_closed {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} {k : Kind} (e : M.Env (Γ.map Kind.type)) (t : Term Γ k) (s : Term [] k)
    (same : t.tm = s.tm) (closed : s.tm.subst blank = s.tm) :
    h.fragmentValue e t = h.fragmentValue (Γ := []) M.nil s := by
  unfold fragmentValue
  have d : Union (Γ.map Kind.type) (.typed s.tm k.type) := by
    rw [← same]
    exact ⟨0, t.typed 0⟩
  have eq := h.value_closed (k := k) (Kind.context Γ) e ⟨0, s.typed 0⟩ d closed
  simpa only [← same] using eq

/-- the first boolean constructor reads as true. -/
theorem SetModel.Standard.fragment_yes {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) : h.fragmentValue e .yes = true := by
  classical
  rw [h.fragment_closed e .yes .yes rfl rfl]
  simp [fragmentValue, value, read, SetModel.atNil]
  rfl

/-- the second boolean constructor reads as false. -/
theorem SetModel.Standard.fragment_no {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) : h.fragmentValue e .no = false := by
  classical
  rw [h.fragment_closed e .no .no rfl rfl]
  simp only [fragmentValue, value, read, SetModel.atNil, cast_eq]
  apply decide_eq_false
  exact (h.bool_distinct .nil ⟨0, (Term.yes : Term [] .bool).typed 0⟩
    ⟨0, (Term.no : Term [] .bool).typed 0⟩).symm

/-- the fragment unit value is the unique unit element. -/
theorem SetModel.Standard.fragment_star {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) : h.fragmentValue e .star = () := rfl

/-- zero reads as zero. -/
theorem SetModel.Standard.fragment_zero {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) : h.fragmentValue e .zero = (0 : Nat) := by
  rw [h.fragment_closed e .zero .zero rfl rfl]
  change h.nat (M.atNil .nat .nil M.nil
    (M.tm .nil ⟨0, (Term.zero : Term [] .nat).typed 0⟩ M.nil)) = 0
  rw [M.atNil_self]
  exact h.nat_zero .nil ⟨0, (Term.zero : Term [] .nat).typed 0⟩

/-- the first thunked constructor reads as the point of the initial algebra. -/
theorem SetModel.Standard.fragment_lz {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) : h.fragmentValue e .lz = Lazy.lz := by
  rw [h.fragment_closed e .lz .lz rfl rfl]
  change h.lazy (M.atNil .lazy .nil M.nil
    (M.tm .nil ⟨0, (Term.lz : Term [] .lazy).typed 0⟩ M.nil)) = .lz
  rw [M.atNil_self]
  exact h.lazy_lz .nil ⟨0, (Term.lz : Term [] .lazy).typed 0⟩

/-- the second thunked constructor reads as the algebra constructor. -/
theorem SetModel.Standard.fragment_ls {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) (g : Term Γ .thunk) :
    h.fragmentValue e (.ls g) = Lazy.ls (h.fragmentValue e g) := by
  let t : Term [.thunk] .lazy := .ls (.var 0 rfl)
  let f : Term [.thunk] .lazy := .force (.var 0 rfl) .star
  let d : Union (Γ.map Kind.type) (.typed g.tm thunkType) := ⟨0, g.typed 0⟩
  let d0 : Union [thunkType] (.typed t.tm lazyType) := ⟨0, t.typed 0⟩
  let f0 : Union [thunkType] (.typed f.tm lazyType) := ⟨0, f.typed 0⟩
  let c := Kind.context Γ
  let x := M.atNil .thunk c e (M.tm c d e)
  have same := h.value_subst (k := .lazy) (Kind.context [.thunk]) c (carries_one d) d0 e
    (show Union (Γ.map Kind.type) (.typed (t.tm.subst (Sub.cons g.tm blank)) lazyType) from
      ⟨0, (Term.ls g).typed 0⟩)
  change h.fragmentValue e (.ls g) = h.value (k := .lazy) (Kind.context [.thunk]) d0
    (M.pull (Sub.cons g.tm blank) (carries_one d) e) at same
  rw [M.pull_one c d e] at same
  rw [same]
  change h.lazy (M.atNil .lazy (Kind.context [.thunk]) (M.ext M.nil x)
    (M.tm (Kind.context [.thunk]) d0 (M.ext M.nil x))) =
      Lazy.ls (fun _ => h.lazy (M.atNil .lazy (Kind.context [.thunk]) (M.ext M.nil x)
        (M.tm (Kind.context [.thunk]) f0 (M.ext M.nil x))))
  exact h.lazy_ls (Kind.context [.thunk]) d0 f0 x _ _ (cast_heq _ _) (cast_heq _ _)

/-- applying a thunk to the unit constructor agrees with the function read from it. -/
theorem SetModel.Standard.fragment_force_star {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) (g : Term Γ .thunk) :
    h.fragmentValue e (.force g .star) = h.fragmentValue e g () := by
  let t : Term [.thunk] .lazy := .force (.var 0 rfl) .star
  let d : Union (Γ.map Kind.type) (.typed g.tm thunkType) := ⟨0, g.typed 0⟩
  let d0 : Union [thunkType] (.typed t.tm lazyType) := ⟨0, t.typed 0⟩
  let c := Kind.context Γ
  have same := h.value_subst (k := .lazy) (Kind.context [.thunk]) c (carries_one d) d0 e
    (show Union (Γ.map Kind.type) (.typed (t.tm.subst (Sub.cons g.tm blank)) lazyType) from
      ⟨0, (Term.force g .star).typed 0⟩)
  change h.fragmentValue e (.force g .star) = h.value (k := .lazy) (Kind.context [.thunk]) d0
    (M.pull (Sub.cons g.tm blank) (carries_one d) e) at same
  rw [M.pull_one c d e] at same
  exact same

/-- applying a thunk to any unit element agrees with function application. -/
theorem SetModel.Standard.fragment_force {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) (g : Term Γ .thunk) (u : Term Γ .unit) :
    h.fragmentValue e (.force g u) = h.fragmentValue e g (h.fragmentValue e u) := by
  let t : Term [.unit, .thunk] .lazy := .force (.var 1 rfl) (.var 0 rfl)
  let c := Kind.context Γ
  let d0 : Union [unitType, thunkType] (.typed t.tm lazyType) := ⟨0, t.typed 0⟩
  let dg : Union (Γ.map Kind.type) (.typed g.tm thunkType) := ⟨0, g.typed 0⟩
  let du : Union (Γ.map Kind.type) (.typed u.tm unitType) := ⟨0, u.typed 0⟩
  let ds : Union (Γ.map Kind.type) (.typed star unitType) := ⟨0, (Term.star : Term Γ .unit).typed 0⟩
  have values : HEq (M.tm c du e) (M.tm c ds e) :=
    M.heq_of_atNil_eq .unit c c e e _ _ (h.unit_unique _ _)
  have env := M.pull_cons_eq (k := .unit) (Kind.context [.thunk]) c
    (Kind.context [.unit, .thunk]) (carries_one dg) (carries_two du dg) (carries_two ds dg)
    du ds e values
  have v1 := h.value_subst (k := .lazy) (Kind.context [.unit, .thunk]) c
    (carries_two du dg) d0 e
    (show Union (Γ.map Kind.type)
      (.typed (t.tm.subst (Sub.cons u.tm (Sub.cons g.tm blank))) lazyType) from
        ⟨0, (Term.force g u).typed 0⟩)
  have v2 := h.value_subst (k := .lazy) (Kind.context [.unit, .thunk]) c
    (carries_two ds dg) d0 e
    (show Union (Γ.map Kind.type)
      (.typed (t.tm.subst (Sub.cons star (Sub.cons g.tm blank))) lazyType) from
        ⟨0, (Term.force g .star).typed 0⟩)
  change h.fragmentValue e (.force g u) = _ at v1
  change h.fragmentValue e (.force g .star) = _ at v2
  rw [env] at v1
  have arg : h.fragmentValue e u = () := rfl
  rw [arg, ← h.fragment_force_star e g]
  exact v1.trans v2.symm

/-- reading a thunk is reading its application to the unit constructor. -/
theorem SetModel.Standard.read_application {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : Ctx} {g : Tm} (c : Contexts Union Γ) (e : M.Env Γ)
    (dg : Union Γ (.typed g thunkType)) (da : Union Γ (.typed (.app true g star) lazyType)) :
    h.read .thunk (M.atNil .thunk c e (M.tm c dg e)) () = h.value (k := .lazy) c da e := by
  let t : Term [.thunk] .lazy := .force (.var 0 rfl) .star
  let d : Union [thunkType] (.typed t.tm lazyType) := ⟨0, t.typed 0⟩
  have same := h.value_subst (k := .lazy) (Kind.context [.thunk]) c (carries_one dg) d e
    (show Union Γ (.typed (t.tm.subst (Sub.cons g blank)) lazyType) from da)
  rw [M.pull_one c dg e] at same
  exact same.symm

/-- every element of a standard kind is read from an element of the closed carrier. -/
theorem SetModel.Standard.read_surjective {M : SetModel.{u} Union} (h : M.Standard)
    (k : Kind) (v : k.set) : ∃ x, h.read k x = v := by
  classical
  cases k with
  | unit =>
    refine ⟨M.tm .nil ⟨0, (Term.star : Term [] .unit).typed 0⟩ M.nil, ?_⟩
    cases v
    rfl
  | bool =>
    cases v with
    | false =>
      refine ⟨M.tm .nil ⟨0, (Term.no : Term [] .bool).typed 0⟩ M.nil, ?_⟩
      change decide (_ = _) = false
      apply decide_eq_false
      exact (h.bool_distinct .nil ⟨0, (Term.yes : Term [] .bool).typed 0⟩
        ⟨0, (Term.no : Term [] .bool).typed 0⟩).symm
    | true =>
      refine ⟨M.tm .nil ⟨0, (Term.yes : Term [] .bool).typed 0⟩ M.nil, ?_⟩
      change decide (_ = _) = true
      exact decide_eq_true rfl
  | nat => exact h.nat_surjective v
  | lazy => exact h.lazy_surjective v
  | thunk =>
    obtain ⟨x, hx⟩ := h.lazy_surjective (v ())
    let c := Kind.context [.lazy]
    let e := M.ext M.nil x
    let b : Tm := .lam true unitType (.var 1)
    have db0 : Judge strict base (omega 0) [lazyType] (.typed b thunkType) := by
      exact .lam (((families_in (omega 0)).unit_form _).source rfl)
        (((families_in (omega 0)).lazy_form _).source rfl) (.var (.there .here))
    have db : Union [lazyType] (.typed b thunkType) := ⟨0, db0⟩
    have dv : Union [lazyType] (.typed (.var 0) lazyType) := ⟨0, .var .here⟩
    have da : Union [lazyType] (.typed (.app true b star) lazyType) := by
      refine ⟨0, ?_⟩
      exact .app db0 (((families_in (omega 0)).star_typed _).source rfl)
    have de : Union [lazyType] (.equal (.app true b star) (.var 0) lazyType) := by
      refine ⟨0, ?_⟩
      exact .beta (((families_in (omega 0)).unit_form _).source rfl)
        (((families_in (omega 0)).lazy_form _).source rfl) (.var (.there .here))
        (((families_in (omega 0)).star_typed _).source rfl)
    refine ⟨M.atNil .thunk c e (M.tm c db e), ?_⟩
    funext u
    cases u
    rw [h.read_application c e db da]
    have eq := M.equal c de da dv e
    have eqval := h.value_heq (k := .lazy) c c da dv e e (heq_of_eq eq)
    rw [eqval]
    change h.lazy (M.atNil .lazy c e (M.tm c dv e)) = v ()
    have newest := M.newest c dv M.nil x
    have closed : M.atNil .lazy c e (M.tm c dv e) = x :=
      eq_of_heq (HEq.trans (cast_heq _ _) newest)
    exact (congrArg h.lazy closed).trans hx

/-- read every variable from an environment of a fragment context. -/
noncomputable def SetModel.Standard.fragmentValues {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) : Values Γ :=
  fun i _k found => h.fragmentValue e (.var i found)

/-- the newest variable reads the element used to extend an environment. -/
theorem SetModel.Standard.fragmentValues_newest {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (k : Kind) (e : M.Env (Γ.map Kind.type))
    (a : M.El (Γ.map Kind.type) k.type e) :
    h.fragmentValues (Γ := k :: Γ) (M.ext e a) 0 k rfl =
      h.read k (M.atNil k (Kind.context Γ) e a) := by
  have d : Union (k.type :: Γ.map Kind.type) (.typed (.var 0) k.type) :=
    ⟨0, (Term.var 0 (Γ := k :: Γ) rfl).typed 0⟩
  have newest : HEq (M.tm (Kind.context (k :: Γ)) d (M.ext e a)) a := by
    cases k <;> exact M.newest (Kind.context (_ :: Γ)) d e a
  exact congrArg (h.read k) (M.atNil_eq_of_heq k (Kind.context (k :: Γ)) (Kind.context Γ)
    (M.ext e a) e _ _ newest)

/-- older variables keep their readings after an environment is extended. -/
theorem SetModel.Standard.fragmentValues_older {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (k l : Kind) (e : M.Env (Γ.map Kind.type))
    (a : M.El (Γ.map Kind.type) k.type e) (i : Nat) (found : Γ[i]? = some l) :
    h.fragmentValues (Γ := k :: Γ) (M.ext e a) (i + 1) l found =
      h.fragmentValues (Γ := Γ) e i l found := by
  let t : Term Γ l := .var i found
  let d : Union (Γ.map Kind.type) (.typed t.tm l.type) := ⟨0, t.typed 0⟩
  let d' : Union ((k :: Γ).map Kind.type) (.typed (t.tm.subst forget) l.type) :=
    ⟨0, (Term.var (i + 1) (Γ := k :: Γ) found).typed 0⟩
  have eq := h.value_subst (Kind.context Γ) (Kind.context (k :: Γ))
    (carries_forget Γ k.type) d (M.ext e a) d'
  rw [M.older (Kind.context (k :: Γ)) (carries_forget Γ k.type) e a] at eq
  exact eq

/-- every standard assignment is represented by an environment of the set model. -/
theorem SetModel.Standard.fragmentValues_cover {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (ρ : Values Γ) : ∃ e, h.fragmentValues (Γ := Γ) e = ρ := by
  induction Γ with
  | nil =>
    refine ⟨M.nil, ?_⟩
    funext i k found
    cases found
  | cons k Γ ih =>
    let tail : Values Γ := fun i l found => ρ (i + 1) l found
    obtain ⟨e, he⟩ := ih tail
    obtain ⟨x, hx⟩ := h.read_surjective k (ρ 0 k rfl)
    let a : M.El (Γ.map Kind.type) k.type e := cast (M.kind_type k (Kind.context Γ) e).symm x
    have ax : M.atNil k (Kind.context Γ) e a = x :=
      eq_of_heq (HEq.trans (cast_heq _ _) (cast_heq _ _))
    refine ⟨M.ext e a, ?_⟩
    funext i l found
    cases i with
    | zero =>
      cases found
      rw [h.fragmentValues_newest, ax, hx]
    | succ i =>
      rw [h.fragmentValues_older]
      exact congrFun (congrFun (congrFun he i) l) found

/-- choose an element representing a standard natural number. -/
noncomputable def SetModel.Standard.natElement {M : SetModel.{u} Union} (h : M.Standard)
    (n : Nat) : M.El [] natType M.nil := Classical.choose (h.nat_surjective n)

/-- the chosen natural element reads as the given number. -/
theorem SetModel.Standard.natElement_read {M : SetModel.{u} Union} (h : M.Standard) (n : Nat) :
    h.nat (h.natElement n) = n := Classical.choose_spec (h.nat_surjective n)

/-- choose an element representing a standard thunked number. -/
noncomputable def SetModel.Standard.lazyElement {M : SetModel.{u} Union} (h : M.Standard)
    (a : Lazy) : M.El [] lazyType M.nil := Classical.choose (h.lazy_surjective a)

/-- the chosen thunked element reads as the given algebra element. -/
theorem SetModel.Standard.lazyElement_read {M : SetModel.{u} Union} (h : M.Standard) (a : Lazy) :
    h.lazy (h.lazyElement a) = a := Classical.choose_spec (h.lazy_surjective a)

/-- interpret the test on the unique elements representing its standard arguments. -/
noncomputable def SetModel.Standard.testValue {M : SetModel.{u} Union} (h : M.Standard)
    (n : Nat) (a : Lazy) : Bool :=
  let e := M.ext M.nil (h.natElement n)
  let e' := M.ext e (M.fromNil .lazy (Kind.context [.nat]) e (h.lazyElement a))
  h.fragmentValue (Γ := [.lazy, .nat]) e' (.test (.var 1 rfl) (.var 0 rfl))

/-- the test reads as the operation determined by its standard arguments. -/
theorem SetModel.Standard.fragment_test {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) (n : Term Γ .nat) (a : Term Γ .lazy) :
    h.fragmentValue e (.test n a) = h.testValue (h.fragmentValue e n) (h.fragmentValue e a) := by
  let t : Term [.lazy, .nat] .bool := .test (.var 1 rfl) (.var 0 rfl)
  let c := Kind.context Γ
  let d0 : Union [lazyType, natType] (.typed t.tm boolType) := ⟨0, t.typed 0⟩
  let dn : Union (Γ.map Kind.type) (.typed n.tm natType) := ⟨0, n.typed 0⟩
  let da : Union (Γ.map Kind.type) (.typed a.tm lazyType) := ⟨0, a.typed 0⟩
  let x := M.atNil .nat c e (M.tm c dn e)
  let y := M.atNil .lazy c e (M.tm c da e)
  have nx : h.natElement (h.fragmentValue e n) = x := by
    apply h.nat_injective
    exact h.natElement_read _
  have ly : h.lazyElement (h.fragmentValue e a) = y := by
    apply h.lazy_injective
    exact h.lazyElement_read _
  have same := h.value_subst (k := .bool) (Kind.context [.lazy, .nat]) c
    (carries_two da dn) d0 e
    (show Union (Γ.map Kind.type)
      (.typed (t.tm.subst (Sub.cons a.tm (Sub.cons n.tm blank))) boolType) from
        ⟨0, (Term.test n a).typed 0⟩)
  change h.fragmentValue e (.test n a) = h.value (k := .bool) (Kind.context [.lazy, .nat]) d0
    (M.pull (Sub.cons a.tm (Sub.cons n.tm blank)) (carries_two da dn) e) at same
  rw [M.pull_two c da dn e] at same
  unfold testValue
  rw [nx, ly]
  exact same

/-- the partial constant has the same value in every fragment context. -/
theorem SetModel.Standard.fragment_nonstandard {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} (e : M.Env (Γ.map Kind.type)) :
    h.fragmentValue e .nonstandard = h.fragmentValue (Γ := []) M.nil .nonstandard :=
  h.fragment_closed e .nonstandard .nonstandard rfl rfl

/-- convertible fragment terms have the same standard value. -/
theorem SetModel.Standard.fragment_equal {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} {k : Kind} (e : M.Env (Γ.map Kind.type)) (a b : Term Γ k)
    (eq : Union (Γ.map Kind.type) (.equal a.tm b.tm k.type)) :
    h.fragmentValue e a = h.fragmentValue e b := by
  let c := Kind.context Γ
  let da : Union (Γ.map Kind.type) (.typed a.tm k.type) := ⟨0, a.typed 0⟩
  let db : Union (Γ.map Kind.type) (.typed b.tm k.type) := ⟨0, b.typed 0⟩
  exact h.value_heq c c da db e e (heq_of_eq (M.equal c eq da db e))

/-- the sides of a proved fragment identity have the same standard value. -/
theorem SetModel.Standard.fragment_identity {M : SetModel.{u} Union} (h : M.Standard)
    {Γ : List Kind} {k : Kind} (e : M.Env (Γ.map Kind.type)) (a b : Term Γ k) {p : Tm}
    (eq : Union (Γ.map Kind.type) (.typed p (.id k.type a.tm b.tm))) :
    h.fragmentValue e a = h.fragmentValue e b := by
  let c := Kind.context Γ
  let da : Union (Γ.map Kind.type) (.typed a.tm k.type) := ⟨0, a.typed 0⟩
  let db : Union (Γ.map Kind.type) (.typed b.tm k.type) := ⟨0, b.typed 0⟩
  exact h.value_heq c c da db e e (heq_of_eq (M.identity c eq da db e))

/-- a standard set interpretation of the union gives denotations on the fragment. -/
theorem SetModel.Standard.fragment {M : SetModel.{u} Union} (h : M.Standard) :
    Nonempty (FragmentSemantics Union) := by
  classical
  let modelEnv : (Γ : List Kind) → Values Γ → M.Env (Γ.map Kind.type) :=
    fun _ ρ => Classical.choose (h.fragmentValues_cover ρ)
  refine ⟨{
    Env := Values
    values := fun {Γ} ρ => h.fragmentValues (modelEnv Γ ρ)
    covers := ?_
    constants := ⟨h.fragmentValue (Γ := []) M.nil .nonstandard, h.testValue⟩
    denote := fun {Γ} {_k} ρ t => h.fragmentValue (modelEnv Γ ρ) t
    var := ?_
    star := ?_
    yes := ?_
    no := ?_
    zero := ?_
    succ := ?_
    lz := ?_
    ls := ?_
    force := ?_
    nonstandard := ?_
    test := ?_
    equal := ?_
    proof := ?_
  }⟩
  · intro Γ ρ
    exact ⟨ρ, Classical.choose_spec (h.fragmentValues_cover ρ)⟩
  · intro Γ k ρ i found
    rfl
  · intro Γ ρ
    exact h.fragment_star (modelEnv Γ ρ)
  · intro Γ ρ
    exact h.fragment_yes (modelEnv Γ ρ)
  · intro Γ ρ
    exact h.fragment_no (modelEnv Γ ρ)
  · intro Γ ρ
    exact h.fragment_zero (modelEnv Γ ρ)
  · intro Γ ρ n
    exact h.fragment_succ (modelEnv Γ ρ) n
  · intro Γ ρ
    exact h.fragment_lz (modelEnv Γ ρ)
  · intro Γ ρ g
    exact h.fragment_ls (modelEnv Γ ρ) g
  · intro Γ ρ g u
    exact h.fragment_force (modelEnv Γ ρ) g u
  · intro Γ ρ
    exact h.fragment_nonstandard (modelEnv Γ ρ)
  · intro Γ ρ n a
    exact h.fragment_test (modelEnv Γ ρ) n a
  · intro Γ k a b eq ρ
    exact h.fragment_equal (modelEnv Γ ρ) a b eq
  · intro Γ k a b p eq ρ
    exact h.fragment_identity (modelEnv Γ ρ) a b eq

/-- **thm:omega, the second half: the union has no set interpretation with the standard types.** -/
theorem no_set_model : ¬ ∃ M : SetModel.{u} Union, Nonempty M.Standard := by
  rintro ⟨M, ⟨h⟩⟩
  exact no_fragment_semantics h.fragment

/-- raw conversion is an equivalence in the finite pure target. -/
def FiniteClass.setoid (N : Nat) : Setoid Tm where
  r := Conv (goal N)
  iseqv := ⟨Conv.refl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- closed raw terms modulo raw conversion in the finite pure target. -/
abbrev FiniteClass (N : Nat) : Type := Quotient (FiniteClass.setoid N)

/-- the class of a raw term in the finite pure target. -/
def finiteClass (N : Nat) (t : Tm) : FiniteClass N := Quot.mk _ t

/-- the raw classes with a representative typed at a closed target type. -/
def FiniteCarrier (N : Nat) (A : Tm) : Type :=
  {x : FiniteClass N // ∃ t, finiteClass N t = x ∧ Judg (goal N) [] (.typed t A)}

/-- a typed closed term gives an element of the corresponding carrier. -/
def FiniteCarrier.term {N : Nat} {A t : Tm} (d : Judg (goal N) [] (.typed t A)) :
    FiniteCarrier N A := ⟨finiteClass N t, t, rfl, d⟩

/-- a typed equality gives equality of its two raw classes. -/
theorem finiteClass_equal {N : Nat} {A t s : Tm} (d : Judg (goal N) [] (.equal t s A)) :
    finiteClass N t = finiteClass N s := Quot.sound d.converts

/-- convertible types have the same predicate of typed closed classes. -/
theorem FiniteCarrier.predicate {N : Nat} {A B : Tm} {i : Nat}
    (d : Judg (goal N) [] (.equal A B (.sort i))) :
    (fun x : FiniteClass N => ∃ t, finiteClass N t = x ∧ Judg (goal N) [] (.typed t A)) =
      (fun x : FiniteClass N => ∃ t, finiteClass N t = x ∧ Judg (goal N) [] (.typed t B)) := by
  funext x
  apply propext
  constructor
  · rintro ⟨t, eq, typed⟩
    exact ⟨t, eq, .conv typed d⟩
  · rintro ⟨t, eq, typed⟩
    exact ⟨t, eq, .conv typed (.symm d)⟩

/-- convertible types have the same carrier of closed terms. -/
theorem FiniteCarrier.congr {N : Nat} {A B : Tm} {i : Nat}
    (d : Judg (goal N) [] (.equal A B (.sort i))) : FiniteCarrier N A = FiniteCarrier N B := by
  unfold FiniteCarrier
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨t, eq, typed⟩
    exact ⟨t, eq, .conv typed d⟩
  · rintro ⟨t, eq, typed⟩
    exact ⟨t, eq, .conv typed (.symm d)⟩

/-- a closed substitution typed for the translated source context. -/
def FiniteSub (N : Nat) (Γ : Ctx) : Type :=
  {σ : Sub // SubTyped (goal N) σ (closeCtx (into N) Γ) []}

/-- translating a formed finite source context gives a formed pure context. -/
theorem Contexts.finiteTarget {N : Nat} {Γ : Ctx}
    (h : Contexts (Judge strict base (omega N)) Γ) : Formed (goal N) (closeCtx (into N) Γ) := by
  induction h with
  | nil => exact .nil
  | cons _ d ih =>
    exact .cons ih ((goal_unrolled N).translates.judg d)

/-- every substitution is its first term followed by its tail. -/
theorem Sub.cons_head_tail (σ : Sub) : Sub.cons (σ 0) (fun n => σ (n + 1)) = σ := by
  funext n
  cases n <;> rfl

/-- substituting in a weakened term uses the tail of the substitution. -/
theorem Tm.shift_subst_tail (A : Tm) (σ : Sub) :
    A.shift.subst σ = A.subst (fun n => σ (n + 1)) := by
  simpa only [Sub.cons_head_tail] using Tm.shift_subst_cons A (σ 0) (fun n => σ (n + 1))

/-- the tail of a typed substitution is typed for the tail context. -/
theorem SubTyped.tail {S : Signature} {Γ Δ : Ctx} {A : Tm} {σ : Sub}
    (h : SubTyped S σ (A :: Γ) Δ) : SubTyped S (fun n => σ (n + 1)) Γ Δ := by
  intro n B found
  have d := h (n + 1) B.shift (.there found)
  rwa [Tm.shift_subst_tail] at d

/-- the head of a typed substitution has the substituted head type. -/
theorem SubTyped.head {S : Signature} {Γ Δ : Ctx} {A : Tm} {σ : Sub}
    (h : SubTyped S σ (A :: Γ) Δ) : Judg S Δ (.typed (σ 0) (A.subst fun n => σ (n + 1))) := by
  have d := h 0 A.shift .here
  rwa [Tm.shift_subst_tail] at d

/-- pointwise raw conversion of typed substitutions in a formed context is typed equality. -/
theorem SubTyped.raw_equal {S : Signature} (sig : Ordered S) {Γ : Ctx} (wf : Formed S Γ) :
    ∀ {σ τ : Sub}, SubTyped S σ Γ [] → SubTyped S τ Γ [] →
      (∀ i, i < Γ.length → Conv S (σ i) (τ i)) → SubEqual S σ τ Γ [] := by
  induction wf with
  | nil =>
    intro σ τ _ _ _
    exact SubEqual.empty
  | @cons Γ A i wf form ih =>
    intro σ τ hs ht raw
    have tails : SubEqual S (fun n => σ (n + 1)) (fun n => τ (n + 1)) Γ [] :=
      ih (SubTyped.tail hs) (SubTyped.tail ht) (fun n bound => raw (n + 1) (by simp; omega))
    have types : Judg S [] (.equal (A.subst fun n => σ (n + 1))
        (A.subst fun n => τ (n + 1)) (.sort i)) := form.functional (SubTyped.tail hs) tails
    have head : Judg S [] (.equal (σ 0) (τ 0) (A.subst fun n => σ (n + 1))) :=
      (raw 0 (by simp)).typed sig .nil (SubTyped.head hs) (.conv (SubTyped.head ht) (.symm types))
    have all := tails.cons head
    simpa only [Sub.cons_head_tail] using all

/-- two closed substitutions agree up to raw conversion on the variables of the context. -/
def FiniteSub.rel {N : Nat} {Γ : Ctx} (σ τ : FiniteSub N Γ) : Prop :=
  ∀ i, i < Γ.length → Conv (goal N) (σ.val i) (τ.val i)

/-- raw pointwise conversion is an equivalence on typed closed substitutions. -/
def FiniteSub.setoid (N : Nat) (Γ : Ctx) : Setoid (FiniteSub N Γ) where
  r := FiniteSub.rel
  iseqv := ⟨fun σ i _ => Conv.refl (σ.val i),
    fun h i hi => (h i hi).symm,
    fun h h' i hi => (h i hi).trans (h' i hi)⟩

/-- environments are classes of typed closed substitutions. -/
abbrev FiniteEnv (N : Nat) (Γ : Ctx) : Type := Quotient (FiniteSub.setoid N Γ)

/-- a closed substitution gives an environment. -/
def FiniteEnv.mk {N : Nat} {Γ : Ctx} (σ : FiniteSub N Γ) : FiniteEnv N Γ := Quot.mk _ σ

/-- the empty substitution defines an empty environment. -/
def FiniteEnv.nil (N : Nat) : FiniteEnv N [] :=
  FiniteEnv.mk ⟨blank, SubTyped.empty⟩

/-- all substitutions for the empty context give the same environment. -/
theorem FiniteEnv.nil_unique {N : Nat} (e : FiniteEnv N []) : e = FiniteEnv.nil N := by
  induction e using Quot.ind with
  | _ σ =>
    apply Quot.sound
    intro i h
    cases h

/-- choose a typed closed substitution representing an environment. -/
noncomputable def FiniteEnv.rep {N : Nat} {Γ : Ctx} (e : FiniteEnv N Γ) : FiniteSub N Γ :=
  Classical.choose (Quot.exists_rep e)

/-- the chosen substitution represents the environment. -/
theorem FiniteEnv.rep_eq {N : Nat} {Γ : Ctx} (e : FiniteEnv N Γ) :
    FiniteEnv.mk (FiniteEnv.rep e) = e := Classical.choose_spec (Quot.exists_rep e)

/-- two representatives of one formed environment are equal typed substitutions. -/
theorem FiniteEnv.rep_typed_equal {N : Nat} {Γ : Ctx}
    (c : Contexts (Judge strict base (omega N)) Γ) (e : FiniteEnv N Γ)
    (σ : FiniteSub N Γ) (eq : FiniteEnv.mk σ = e) :
    SubEqual (goal N) (FiniteEnv.rep e).val σ.val (closeCtx (into N) Γ) [] := by
  have rel : FiniteSub.rel (FiniteEnv.rep e) σ :=
    Quotient.exact ((FiniteEnv.rep_eq e).trans eq.symm)
  apply SubTyped.raw_equal (goal_ordered N) c.finiteTarget (FiniteEnv.rep e).property σ.property
  intro i hi
  apply rel i
  simpa only [closeCtx, List.length_map] using hi

/-- the carrier of a source type at a closed-substitution environment. -/
noncomputable def finiteEl (N : Nat) (Γ : Ctx) (A : Tm) (e : FiniteEnv N Γ) : Type :=
  FiniteCarrier N ((A.close (into N)).subst (FiniteEnv.rep e).val)

/-- a source typing gives an element of the translated closed-term carrier. -/
noncomputable def finiteTm {N : Nat} {Γ : Ctx} {t A : Tm}
    (d : Judge strict base (omega N) Γ (.typed t A)) (e : FiniteEnv N Γ) :
    finiteEl N Γ A e := by
  have typed := ((goal_unrolled N).translates.judg d).subst (FiniteEnv.rep e).property
  exact FiniteCarrier.term typed

/-- every lookup in a translated context comes from a source lookup. -/
theorem Lookup.unclose {κ : Closing} (closed : κ.Closed) {Γ : Ctx} {n : Nat} {B : Tm}
    (h : Lookup (closeCtx κ Γ) n B) : ∃ A, Lookup Γ n A ∧ B = A.close κ := by
  induction Γ generalizing n B with
  | nil => cases h
  | cons A Γ ih =>
    cases h with
    | here =>
      exact ⟨A.shift, .here, (Tm.close_shift closed A).symm⟩
    | there h =>
      obtain ⟨C, found, rfl⟩ := ih h
      exact ⟨C.shift, .there found, (Tm.close_shift closed C).symm⟩

/-- a closed substitution for an extended environment. -/
noncomputable def finiteExtSub {N : Nat} {Γ : Ctx} {A : Tm} (e : FiniteEnv N Γ)
    (x : finiteEl N Γ A e) : FiniteSub N (A :: Γ) := by
  let t := Classical.choose x.property
  have typed := (Classical.choose_spec x.property).2
  exact ⟨Sub.cons t (FiniteEnv.rep e).val, (FiniteEnv.rep e).property.cons typed⟩

/-- extend a closed-substitution environment by a typed closed-term class. -/
noncomputable def finiteExt {N : Nat} {Γ : Ctx} {A : Tm} (e : FiniteEnv N Γ)
    (x : finiteEl N Γ A e) : FiniteEnv N (A :: Γ) := FiniteEnv.mk (finiteExtSub e x)

/-- the closed substitution induced by a source substitution and an environment. -/
noncomputable def finitePullSub {N : Nat} {Γ Δ : Ctx} (σ : Sub)
    (h : Carries (Judge strict base (omega N)) σ Γ Δ) (e : FiniteEnv N Δ) : FiniteSub N Γ := by
  let κ := into N
  let τ := (FiniteEnv.rep e).val
  let ρ : Sub := fun n => ((σ n).close κ).subst τ
  have typed : SubTyped (goal N) ρ (closeCtx κ Γ) [] := by
    intro n B found
    have closed := (goal_unrolled N).translates.closed
    obtain ⟨A, lookup, rfl⟩ := Lookup.unclose closed found
    have d := ((goal_unrolled N).translates.judg (h n A lookup)).subst
      (FiniteEnv.rep e).property
    simp only [Form.close, Form.subst, Tm.close_subst closed, Tm.subst_subst] at d
    exact d
  exact ⟨ρ, typed⟩

/-- pull a finite-model environment along a typed source substitution. -/
noncomputable def finitePull {N : Nat} {Γ Δ : Ctx} (σ : Sub)
    (h : Carries (Judge strict base (omega N)) σ Γ Δ) (e : FiniteEnv N Δ) : FiniteEnv N Γ :=
  FiniteEnv.mk (finitePullSub σ h e)

/-- elements of equal subtype predicates are equal when their classes agree. -/
theorem subtype_heq_of_pred {α : Type} {p q : α → Prop} (eq : p = q)
    (x : Subtype p) (y : Subtype q) (same : x.val = y.val) : HEq x y := by
  cases eq
  exact heq_of_eq (Subtype.ext same)

/-- heterogeneously equal subtype elements have the same underlying value. -/
theorem subtype_value_of_heq {α : Type} {p q : α → Prop} (pred : p = q)
    (x : Subtype p) (y : Subtype q) (eq : HEq x y) : x.val = y.val := by
  cases pred
  exact congrArg Subtype.val (eq_of_heq eq)

/-- substitution gives the same finite carrier for a source type. -/
theorem finiteEl_subst {N : Nat} {Γ Δ : Ctx} {A : Tm} {i : Nat} {σ : Sub}
    (c : Contexts (Judge strict base (omega N)) Γ)
    (h : Carries (Judge strict base (omega N)) σ Γ Δ)
    (d : Judge strict base (omega N) Γ (.typed A (.sort i))) (e : FiniteEnv N Δ) :
    finiteEl N Δ (A.subst σ) e = finiteEl N Γ A (finitePull σ h e) := by
  let q := finitePull σ h e
  let r := finitePullSub σ h e
  have eq : FiniteEnv.mk r = q := rfl
  have reps := FiniteEnv.rep_typed_equal c q r eq
  have conv := ((goal_unrolled N).translates.judg d).functional (FiniteEnv.rep q).property reps
  have carriers := FiniteCarrier.congr conv
  symm
  unfold finiteEl
  apply carriers.trans
  congr 1
  simp only [Tm.close_subst (goal_unrolled N).translates.closed, Tm.subst_subst]
  rfl

/-- substitution gives the same predicate on closed term classes. -/
theorem finitePred_subst {N : Nat} {Γ Δ : Ctx} {A : Tm} {i : Nat} {σ : Sub}
    (c : Contexts (Judge strict base (omega N)) Γ)
    (h : Carries (Judge strict base (omega N)) σ Γ Δ)
    (d : Judge strict base (omega N) Γ (.typed A (.sort i))) (e : FiniteEnv N Δ) :
    (fun x : FiniteClass N => ∃ t, finiteClass N t = x ∧
      Judg (goal N) [] (.typed t (((A.subst σ).close (into N)).subst (FiniteEnv.rep e).val))) =
    (fun x : FiniteClass N => ∃ t, finiteClass N t = x ∧
      Judg (goal N) [] (.typed t
        ((A.close (into N)).subst (FiniteEnv.rep (finitePull σ h e)).val))) := by
  let q := finitePull σ h e
  let r := finitePullSub σ h e
  have reps := FiniteEnv.rep_typed_equal c q r rfl
  have conv := ((goal_unrolled N).translates.judg d).functional (FiniteEnv.rep q).property reps
  have pred := FiniteCarrier.predicate conv
  simpa only [Tm.close_subst (goal_unrolled N).translates.closed, Tm.subst_subst,
    r, finitePullSub, Sub.close] using pred.symm

/-- substitution preserves the element of every typed source term. -/
theorem finiteTm_subst {N : Nat} {Γ Δ : Ctx} {A t : Tm} {σ : Sub}
    (c : Contexts (Judge strict base (omega N)) Γ)
    (h : Carries (Judge strict base (omega N)) σ Γ Δ)
    (d : Judge strict base (omega N) Γ (.typed t A))
    (d' : Judge strict base (omega N) Δ (.typed (t.subst σ) (A.subst σ)))
    (e : FiniteEnv N Δ) : HEq (finiteTm d' e) (finiteTm d (finitePull σ h e)) := by
  let q := finitePull σ h e
  let r := finitePullSub σ h e
  have reps := FiniteEnv.rep_typed_equal c q r rfl
  have typed := (goal_unrolled N).translates.judg d
  obtain ⟨i, form⟩ := typed.regular (goal_ordered N) c.finiteTarget
  have typeEq := form.functional (FiniteEnv.rep q).property reps
  have pred := FiniteCarrier.predicate typeEq
  have termEq := typed.functional (FiniteEnv.rep q).property reps
  have classes := (finiteClass_equal termEq).symm
  have closed := (goal_unrolled N).translates.closed
  apply subtype_heq_of_pred ?_ (finiteTm d' e) (finiteTm d q) ?_
  · simpa only [finiteEl, Tm.close_subst closed, Tm.subst_subst, r, finitePullSub, Sub.close]
      using pred.symm
  · simpa only [finiteTm, FiniteCarrier.term, Tm.close_subst closed, Tm.subst_subst, r,
      finitePullSub, Sub.close] using classes

/-- forgetting an extension recovers the original finite environment. -/
theorem finitePull_forget {N : Nat} {Γ : Ctx} {A : Tm}
    (h : Carries (Judge strict base (omega N)) forget Γ (A :: Γ))
    (e : FiniteEnv N Γ) (x : finiteEl N Γ A e) : finitePull forget h (finiteExt e x) = e := by
  have rel : FiniteSub.rel (FiniteEnv.rep (finiteExt e x)) (finiteExtSub e x) :=
    Quotient.exact (FiniteEnv.rep_eq (finiteExt e x))
  apply Eq.trans ?_ (FiniteEnv.rep_eq e)
  apply Quot.sound
  intro i bound
  have conv := rel (i + 1) (by simp; omega)
  change Conv (goal N) ((FiniteEnv.rep (finiteExt e x)).val (i + 1))
    ((FiniteEnv.rep e).val i)
  exact conv

/-- a pulled extended environment consists of its tail and newest element. -/
theorem finitePull_pairs {N : Nat} {Γ Δ : Ctx} {A : Tm} {σ : Sub}
    (c : Contexts (Judge strict base (omega N)) (A :: Γ))
    (h : Carries (Judge strict base (omega N)) σ (A :: Γ) Δ)
    (tail : Carries (Judge strict base (omega N)) (fun n => σ (n + 1)) Γ Δ)
    (d : Judge strict base (omega N) Δ (.typed (σ 0) (A.subst fun n => σ (n + 1))))
    (e : FiniteEnv N Δ) (a : finiteEl N Γ A (finitePull (fun n => σ (n + 1)) tail e))
    (same : HEq a (finiteTm d e)) :
    finitePull σ h e = finiteExt (finitePull (fun n => σ (n + 1)) tail e) a := by
  cases c with
  | @cons Γ A i c form =>
    let τ : Sub := fun n => σ (n + 1)
    let q := finitePull τ tail e
    have pred := finitePred_subst c tail form e
    have classes := subtype_value_of_heq pred.symm a (finiteTm d e) same
    have chosen := (Classical.choose_spec a.property).1
    have head : Conv (goal N) (((σ 0).close (into N)).subst (FiniteEnv.rep e).val)
        (Classical.choose a.property) := by
      exact @Quotient.exact Tm (FiniteClass.setoid N) _ _ (classes.symm.trans chosen.symm)
    have rel : FiniteSub.rel (FiniteEnv.rep q) (finitePullSub τ tail e) :=
      Quotient.exact (FiniteEnv.rep_eq q)
    apply Quot.sound
    intro n bound
    cases n with
    | zero => exact head
    | succ n =>
      have out := rel n (by simp at bound; omega)
      exact out.symm

/-- the newest variable of a finite environment is the extending element. -/
theorem finiteTm_newest {N : Nat} {Γ : Ctx} {A : Tm}
    (c : Contexts (Judge strict base (omega N)) (A :: Γ))
    (d : Judge strict base (omega N) (A :: Γ) (.typed (.var 0) A.shift))
    (e : FiniteEnv N Γ) (x : finiteEl N Γ A e) : HEq (finiteTm d (finiteExt e x)) x := by
  cases c with
  | @cons Γ A i c form =>
    let q := finiteExt e x
    let r := finiteExtSub e x
    have reps := FiniteEnv.rep_typed_equal (Contexts.cons c form) q r rfl
    have ty := (goal_unrolled N).translates.judg form
    have wide := ty.weaken (A.close (into N))
    have typeEq := wide.functional (FiniteEnv.rep q).property reps
    have pred := FiniteCarrier.predicate typeEq
    have head := reps 0 (A.close (into N)).shift .here
    have classes := (finiteClass_equal head).trans (Classical.choose_spec x.property).1
    apply subtype_heq_of_pred ?_ (finiteTm d q) x ?_
    · simpa only [finiteEl, Tm.close_shift (goal_unrolled N).translates.closed,
        Tm.shift_subst_cons, r, finiteExtSub] using pred
    · simpa only [finiteTm, FiniteCarrier.term, Tm.close, Tm.subst, r, finiteExtSub, Sub.cons]
        using classes

/-- translated convertible source terms give the same carrier element. -/
theorem finiteTm_equal {N : Nat} {Γ : Ctx} {A t s : Tm}
    (eq : Judge strict base (omega N) Γ (.equal t s A))
    (dt : Judge strict base (omega N) Γ (.typed t A))
    (ds : Judge strict base (omega N) Γ (.typed s A)) (e : FiniteEnv N Γ) :
    finiteTm dt e = finiteTm ds e := by
  apply Subtype.ext
  apply finiteClass_equal
  exact ((goal_unrolled N).translates.judg eq).subst (FiniteEnv.rep e).property

/-- an inhabited translated identity has equal carrier elements. -/
theorem finiteTm_identity {N : Nat} {Γ : Ctx} {A t s p : Tm}
    (proof : Judge strict base (omega N) Γ (.typed p (.id A t s)))
    (dt : Judge strict base (omega N) Γ (.typed t A))
    (ds : Judge strict base (omega N) Γ (.typed s A)) (e : FiniteEnv N Γ) :
    finiteTm dt e = finiteTm ds e := by
  apply Subtype.ext
  apply finiteClass_equal
  have out := ((goal_unrolled N).translates.judg proof).subst (FiniteEnv.rep e).property
  have sig := goal_ordered N
  have rel := Interprets.term
    (sig.model ⟨fun _ => none, fun _ _ => none, fun _ => .unit⟩) out
  exact (rel.proof sig).1.checked.equal

/-- the finite theory has a set interpretation by closed terms of the pure target. -/
noncomputable def finiteModel (N : Nat) : SetModel.{0} (Judge strict base (omega N)) where
  Env := FiniteEnv N
  El := finiteEl N
  tm := fun _ d e => finiteTm d e
  nil := FiniteEnv.nil N
  nil_unique := FiniteEnv.nil_unique
  ext := finiteExt
  pull := finitePull
  newest := finiteTm_newest
  older := fun _ h e a => finitePull_forget h e a
  pairs := fun c _ h tail d e a same => finitePull_pairs c h tail d e a same
  type_subst := fun c _ h d e => finiteEl_subst c h d e
  term_subst := fun c _ h d d' e => finiteTm_subst c h d d' e
  equal := fun _ eq d d' e => finiteTm_equal eq d d' e
  identity := fun _ eq d d' e => finiteTm_identity eq d d' e

end LambdaP.Full.Stages.LazyNat
