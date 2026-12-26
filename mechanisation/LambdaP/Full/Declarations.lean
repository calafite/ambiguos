/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Basic
import LambdaP.Full.Reduction

/-!
# checking declarations against their prefix

a family is checked before its name is available. the only recursive
occurrences are the marked fields. primitive tables act on canonical trees,
and their answers have to agree after dropping the parameters.
-/

namespace LambdaP.Full

/-- the signature before the first declaration. -/
def Signature.empty : Signature := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- extends one of the name spaces. -/
def insertAt {α : Type} (table : Nat → Option α) (i : Nat) (a : α) (j : Nat) : Option α :=
  if j = i then some a else table j

/-- adds one mutual family. -/
def Signature.family (S : Signature) (f : Nat) (F : Family) : Signature :=
  { S with families := insertAt S.families f F }

/-- adds one atomic operation. -/
def Signature.operation (S : Signature) (o : Nat) (p : Primitive) : Signature :=
  { S with primitives := insertAt S.primitives o p }

/-- adds a transparent constant. -/
def Signature.define (S : Signature) (g : Nat) (A body : Tm) : Signature :=
  { S with definitions := insertAt S.definitions g (A, body) }

/-- lets a definition be called as a higher-order primitive, with the marks of its arguments. -/
def Signature.callable (S : Signature) (g : Nat) (ks : List Bool) : Signature :=
  { S with operations := insertAt S.operations g ks }

/-- all checks for the declaration of a mutual family. -/
inductive Family.Checked (S : Signature) (F : Family) : Prop where
  | intro {level : Ctx → Tm → Nat} : F.Targets →
      (∀ before t after, F.params = before ++ t :: after →
        Judg S before.reverse (.typed t (.sort (level before.reverse t)))) →
      (∀ Δ t, Declared F Δ t → level (Δ.reverse ++ F.params.reverse) t ≤ F.level) →
      (∀ Δ t, Declared F Δ t → Judg S (Δ.reverse ++ F.params.reverse)
        (.typed t (.sort (level (Δ.reverse ++ F.params.reverse) t)))) →
      (∀ Δ N ix, IndexUse F Δ N ix → Judg S (Δ.reverse ++ F.params.reverse)
        (.fields ix (bound N.indices) (F.base Δ))) → F.Checked S

/-- formation from a checked declaration available in the current signature. -/
theorem Family.Checked.form {S F f j M Γ p ix} (h : Family.Checked S F)
    (family : S.families f = some F) (member : F.members[j]? = some M)
    (params : Judg S Γ (.fields p (bound F.params) blank))
    (indices : Judg S Γ (.fields ix (bound M.indices) (p.spineSub blank))) :
    Judg S Γ (.typed (.data f j p ix) (.sort F.level)) := by
  cases h with
  | intro targets pars small types uses =>
      exact .data family member params indices targets pars small types uses

/-- codes two natural numbers by counting the low bits equal to one. -/
def code : Nat → Nat → Nat
  | 0, b => 2 * b
  | a + 1, b => 2 * code a b + 1

/-- the code determines both numbers. -/
theorem code_inj {a b c d} (h : code a b = code c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> simp only [code] at h <;> omega
  | succ a ih =>
      cases c with
      | zero => simp only [code] at h; omega
      | succ c =>
          simp only [code] at h
          obtain ⟨rfl, rfl⟩ := ih (c := c) (by omega)
          exact ⟨rfl, rfl⟩

/-- tags are distinct across families and members as well as constructors. -/
def tag (f j c : Nat) : Nat := code (code f j) c

/-- no two constructors share a tag. -/
theorem tag_inj {f j c f' j' c'} (h : tag f j c = tag f' j' c') :
    f = f' ∧ j = j' ∧ c = c' :=
  let eq := code_inj h
  ⟨(code_inj eq.1).1, (code_inj eq.1).2, eq.2⟩

/-- the ordinary arguments, instantiated over the parameters. -/
def ordinaryContext (p : Tm) (before : List Arg) : Ctx :=
  (substTele (p.spineSub blank) 0
    ((before.filterMap Arg.ordinary?).map fun t => (true, t))).reverse.map Prod.snd

/-- one step of the first order condition. the type converts to the literals or to a member of a
family, and every retained field of every constructor of the member is again in the set `P`,
read in the preceding ordinary context. for primitive data every field must be retained. -/
def FirstStep (S : Signature) (allFields : Bool) (P : Ctx → Tm → Prop) (Γ : Ctx) (A : Tm) :
    Prop :=
  Judg S Γ (.equal A .litTy (.sort 0)) ∨
    ∃ f F j M p ix, S.families f = some F ∧ F.members[j]? = some M ∧
      Judg S Γ (.equal A (.data f j p ix) (.sort F.level)) ∧
      ∀ C ∈ M.ctors, ∀ before a after, C.args = before ++ a :: after →
        (allFields = true → a.kept = true) ∧
        (a.kept = true → P (ordinaryContext p before ++ Γ)
          ((a.type f F.params.length (ordinals before)).subst
            (Sub.upN (ordinals before) (p.spineSub blank))))

/-- the first order condition: the largest family of types closed under `FirstStep`. a type is
first order when some set containing it is closed under the step, so each type on every finite
path has one head, a literal or a family member, chosen once for that type. -/
def FirstOrderWith (S : Signature) (allFields : Bool) (Γ : Ctx) (A : Tm) : Prop :=
  ∃ P : Ctx → Tm → Prop, (∀ Γ A, P Γ A → FirstStep S allFields P Γ A) ∧ P Γ A

/-- a first order type in its preceding argument context: every field is retained. -/
def FirstOrder (S : Signature) (Γ : Ctx) (A : Tm) : Prop := FirstOrderWith S true Γ A

/-- the step holds of every first order type, and the fields are again first order. -/
theorem FirstOrderWith.step {S allFields Γ A} (h : FirstOrderWith S allFields Γ A) :
    FirstStep S allFields (FirstOrderWith S allFields) Γ A := by
  obtain ⟨P, closed, mem⟩ := h
  rcases closed _ _ mem with eq | ⟨f, F, j, M, p, ix, found, member, eq, fields⟩
  · exact .inl eq
  · refine .inr ⟨f, F, j, M, p, ix, found, member, eq, fun C hC before a after e => ?_⟩
    obtain ⟨all, kept⟩ := fields C hC before a after e
    exact ⟨all, fun k => ⟨P, closed, kept k⟩⟩

/-- the earlier encoding of the first order condition: each path of at most this length sees only
data and literal types up to conversion, the family chosen anew at each depth. it is weaker than
`FirstOrderWith` unless the head of a type is determined by conversion. kept to state the
comparison. -/
def DataPaths (S : Signature) (allFields : Bool) : Nat → Ctx → Tm → Prop
  | 0, _, _ => True
  | n + 1, Γ, A =>
    Judg S Γ (.equal A .litTy (.sort 0)) ∨
    ∃ f F j M p ix, S.families f = some F ∧ F.members[j]? = some M ∧
      Judg S Γ (.equal A (.data f j p ix) (.sort F.level)) ∧
      ∀ C ∈ M.ctors, ∀ before a after, C.args = before ++ a :: after →
        (allFields = true → a.kept = true) ∧
        (a.kept = true → DataPaths S allFields n (ordinaryContext p before ++ Γ)
          ((a.type f F.params.length (ordinals before)).subst
            (Sub.upN (ordinals before) (p.spineSub blank))))

/-- the largest family closed under the step satisfies the condition at every depth, so every
signature accepted by `FirstOrderWith` was accepted by the earlier encoding. -/
theorem FirstOrderWith.paths {S allFields Γ A} (h : FirstOrderWith S allFields Γ A) :
    ∀ n, DataPaths S allFields n Γ A := by
  obtain ⟨P, closed, mem⟩ := h
  intro n
  induction n generalizing Γ A with
  | zero => trivial
  | succ n ih =>
    rcases closed _ _ mem with eq | ⟨f, F, j, M, p, ix, found, member, eq, fields⟩
    · exact .inl eq
    · refine .inr ⟨f, F, j, M, p, ix, found, member, eq, fun C hC before a after e => ?_⟩
      obtain ⟨all, kept⟩ := fields C hC before a after e
      exact ⟨all, fun k => ih (kept k)⟩

/-- the literal type is first order, in any context. -/
theorem FirstOrderWith.literal (S : Signature) (allFields : Bool) (Γ : Ctx) :
    FirstOrderWith S allFields Γ .litTy :=
  ⟨fun _ A => A = .litTy, fun _ _ h => .inl (by subst h; exact .reflexive .litTy), rfl⟩

/-- canonical first order trees and tuples, with their runtime representation.
the flag distinguishes tuples from single trees. -/
inductive Canonical (S : Signature) : Bool → Tm → Val → Prop where
  | lit {n} : Canonical S false (.lit n) (.lit n)
  | con {f F j M c C p a v} : S.families f = some F → F.members[j]? = some M →
      M.ctors[c]? = some C → (∀ field ∈ C.args, field.kept = true) →
      p.Scoped 0 → p.IsSpine → Canonical S true a v →
      Canonical S false (.con f j c p a) (.con (tag f j c) v)
  | nil : Canonical S true .nil .nil
  | cons {a v s w} : Canonical S false a v → Canonical S true s w →
      Canonical S true (.cons a s) (.pair v w)

/-- canonical inputs and outputs are closed and ground. -/
theorem Canonical.closed {S k a v} (h : Canonical S k a v) : a.Scoped 0 ∧ Ground v := by
  induction h with
  | lit => exact ⟨trivial, .lit _⟩
  | con _ _ _ _ p _ _ ih => exact ⟨⟨p, ih.1⟩, .con ih.2⟩
  | nil => exact ⟨trivial, .nil⟩
  | cons _ _ ih it => exact ⟨⟨ih.1, it.1⟩, .pair ih.2 it.2⟩

/-- atomic tables are total on well typed canonical inputs. every defined
entry is canonical, typed, and agrees with one table on runtime trees. -/
structure Primitive.Checked (S : Signature) (p : Primitive) : Prop where
  args : ∀ before t after, p.args = before ++ t :: after →
    (∃ i, Judg S before.reverse (.typed t (.sort i))) ∧ FirstOrder S before.reverse t
  result : (∃ i, Judg S p.args.reverse (.typed p.result (.sort i))) ∧
    FirstOrder S p.args.reverse p.result
  total : ∀ a v, Canonical S true a v → Judg S [] (.fields a (bound p.args) blank) →
    ∃ out, p.lookup a = some out
  entries : ∀ key out, p.table key = some out →
    ∃ (a : Tm) (v w : Val), a.skeleton = some key ∧ Canonical S true a v ∧
      Judg S [] (.fields a (bound p.args) blank) ∧
      Judg S [] (.typed out (p.result.instSpine a)) ∧ Canonical S false out w

/-- a runtime table can omit entries and must agree on each entry it keeps. -/
def Primitive.Restriction (S : Signature) (p : Primitive) (δ : Val → Option Val) : Prop :=
  ∀ v w, δ v = some w → ∃ a out, Canonical S true a v ∧ p.lookup a = some out ∧
    Canonical S false out w

/-- a closed kernel definition checked before its name is available. -/
def DefinitionChecked (S : Signature) (A body : Tm) : Prop :=
  A.Scoped 0 ∧ body.Scoped 0 ∧ (∃ i, Judg S [] (.typed A (.sort i))) ∧
    Judg S [] (.typed body A)

/-- finite pure signatures in declaration order. structural definitions enter
here by their kernel recursor terms. a higher-order primitive abbreviates an earlier
definition with a binder for each of its arguments. runtime checks are separate. -/
inductive Ordered : Signature → Prop where
  | empty : Ordered .empty
  | family {S f F} : Ordered S → S.families f = none → F.Checked S →
      Ordered (S.family f F)
  | operation {S o p} : Ordered S → S.primitives o = none → p.Checked S →
      Ordered (S.operation o p)
  | define {S g A body} : Ordered S → S.definitions g = none → DefinitionChecked S A body →
      Ordered (S.define g A body)
  | higher {S g ks A body} : Ordered S → S.operations g = none →
      S.definitions g = some (A, body) → (methodBody ks body).isSome = true →
      Ordered (S.callable g ks)

end LambdaP.Full
