/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PureKernel
import LambdaP.Full.Examples

/-!
# the booleans and a table over them

a signature with a plain family and an atomic table on its elements. the tree condition is not
assumed: it is the plain case proved in `PlainFamilies`. the table is checked using the
interpretation of the signature before it, which excludes a literal at a boolean argument.
-/

namespace LambdaP.Full.PlainExamples

/-- the booleans: one member with two constructors without fields. -/
def boolFamily : Family := ⟨[], 0, [⟨[], [⟨[], .nil⟩, ⟨[], .nil⟩]⟩]⟩

/-- the boolean type. -/
abbrev boolType : Tm := .data 0 0 .nil .nil

/-- the signature with the booleans. -/
def signature : Signature := Signature.empty.family 0 boolFamily

/-- a runtime with no globals, used to read the model. -/
def emptyRun : Runtime := ⟨fun _ => none, fun _ _ => none, fun _ => .trap⟩

/-- the booleans are plain. -/
theorem bool_plain : boolFamily.Plain := by
  refine ⟨rfl, ?_⟩
  intro M hM
  simp [boolFamily] at hM
  subst hM
  refine ⟨rfl, ?_⟩
  intro C hC
  simp at hC
  rcases hC with rfl | rfl <;> exact ⟨rfl, fun a ha => by simp at ha⟩

/-- the booleans need no earlier declarations. -/
theorem bool_checked (S : Signature) : boolFamily.Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => Examples.no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, boolFamily]
  · intro Δ t d
    cases d with
    | index m h => simp [boolFamily] at m; subst m; exact Examples.no_split h
    | ordinary m c h | domain m c h _ =>
        simp [boolFamily] at m; subst m; simp at c
        rcases c with rfl | rfl <;> exact Examples.no_split h
  · intro Δ N ix d
    cases d with
    | child m c h _ =>
        simp [boolFamily] at m; subst m; simp at c
        rcases c with rfl | rfl <;> exact Examples.no_split h
    | result m c =>
        simp [boolFamily] at m; subst m; simp at c
        rcases c with rfl | rfl <;> exact .nil

/-- the signature is ordered. -/
theorem ordered : Ordered signature := .family .empty rfl (bool_checked _)

/-- the only family is the booleans. -/
theorem plain_signature : ∀ f F, signature.families f = some F → F.Plain := by
  intro f F h
  simp [signature, Signature.family, insertAt, Signature.empty] at h
  obtain ⟨rfl, rfl⟩ := h
  exact bool_plain


/-- the booleans have canonicity: a closed boolean reduces to `false` or to `true`. -/
theorem bool_canonical {b : Tm} (d : Typed signature b boolType) :
    Steps signature b (.con 0 0 0 .nil .nil) ∨ Steps signature b (.con 0 0 1 .nil .nil) := by
  obtain ⟨F, M, C, c, p₁, a₁, found, member, ctor, r⟩ :=
    (ordered.plain_pureKernel plain_signature emptyRun).canonical d
  simp [signature, Signature.family, insertAt, Signature.empty] at found
  subst found
  simp [boolFamily] at member
  subst member
  obtain ⟨dp, da⟩ := r.2.1.conInv rfl rfl ctor
  have hp : p₁ = .nil := dp.fields_nil
  match c, ctor with
  | 0, ctor =>
    simp at ctor
    subst ctor
    have ha : a₁ = .nil := da.fields_nil
    subst hp ha
    exact .inl r.1
  | 1, ctor =>
    simp at ctor
    subst ctor
    have ha : a₁ = .nil := da.fields_nil
    subst hp ha
    exact .inr r.1
  | c + 2, ctor => simp at ctor


/-- a primitive from the booleans to the literals. -/
def toLit : Primitive :=
  ⟨[boolType], .litTy, fun a => match a with
    | .cons (.con 0 0 0 .nil) .nil => some (.lit 0)
    | .cons (.con 0 0 1 .nil) .nil => some (.lit 1)
    | _ => none⟩

/-- the booleans are a type. -/
theorem bool_typed (Γ : Ctx) : Judg signature Γ (.typed boolType (.sort 0)) :=
  (bool_checked _).form rfl rfl .nil .nil

/-- the booleans are first order at every depth. -/
theorem bool_first_order (Γ : Ctx) : FirstOrder signature Γ boolType := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    refine .inr ⟨0, boolFamily, 0, ⟨[], [⟨[], .nil⟩, ⟨[], .nil⟩]⟩, .nil, .nil, rfl, rfl,
      .reflexive (bool_typed Γ), ?_⟩
    intro C hC before a after e
    simp at hC
    rcases hC with rfl | rfl <;> exact Examples.no_split e

/-- a constructor of the booleans is typed. -/
theorem con_typed (c : Nat) (ctor : c < 2) :
    Judg signature [] (.typed (.con 0 0 c .nil .nil) boolType) := by
  match c, ctor with
  | 0, _ => exact .con (F := boolFamily) (C := ⟨[], .nil⟩) rfl rfl rfl .nil .nil (bool_typed _)
  | 1, _ => exact .con (F := boolFamily) (C := ⟨[], .nil⟩) rfl rfl rfl .nil .nil (bool_typed _)


/-- the literal type is first order at every depth. -/
theorem literal_first_order (S : Signature) (Γ : Ctx) : FirstOrder S Γ .litTy := by
  intro n
  cases n with
  | zero => trivial
  | succ => exact .inl (.reflexive .litTy)

/-- the table is total on typed canonical booleans, with typed answers. -/
theorem toLit_checked : toLit.Checked signature where
  args := by
    intro before t after h
    obtain ⟨rfl, rfl, _⟩ := Examples.split_one h
    exact ⟨⟨0, bool_typed _⟩, bool_first_order _⟩
  result := ⟨⟨0, .litTy⟩, literal_first_order _ _⟩
  total := by
    intro a v tree args
    cases tree with
    | nil => cases args
    | @cons x v₀ s w₀ hx ht =>
      cases args with
      | cons dx rest =>
        cases ht with
        | nil =>
          have value : x.IsValue := by cases hx <;> trivial
          have steps : ∀ {u}, Steps signature x u → x = u := by
            intro u h
            cases h with
            | refl => rfl
            | step h _ => exact (h.value signature rfl value).elim
          rcases bool_canonical dx with h | h
          · rw [steps h]; exact ⟨_, rfl⟩
          · rw [steps h]; exact ⟨_, rfl⟩
        | cons => cases rest
  entries := by
    intro key out entry
    simp only [toLit] at entry
    split at entry
    · cases entry
      exact ⟨.cons (.con 0 0 0 .nil .nil) .nil, _, _, rfl,
        .cons (.con rfl rfl rfl (by simp) trivial trivial .nil) .nil,
        .cons (con_typed 0 (by decide)) .nil, .lit, .lit⟩
    · cases entry
      exact ⟨.cons (.con 0 0 1 .nil .nil) .nil, _, _, rfl,
        .cons (.con rfl rfl rfl (by simp) trivial trivial .nil) .nil,
        .cons (con_typed 1 (by decide)) .nil, .lit, .lit⟩
    · cases entry


/-- the signature with the booleans and the table. -/
def extended : Signature := signature.operation 0 toLit

/-- the table is checked against the booleans, so the signature is ordered. -/
theorem extended_ordered : Ordered extended := .operation ordered rfl toLit_checked

/-- adding the table adds no family. -/
theorem extended_plain : ∀ f F, extended.families f = some F → F.Plain := plain_signature

/-- the fundamental lemma for the booleans with a table on them. -/
theorem extended_model (R : Runtime) : Interprets extended extended R :=
  extended_ordered.plainModel extended_plain R

/-- the table computes at `true`. -/
theorem toLit_true : Equal extended (.prim 0 (.cons (.con 0 0 1 .nil .nil) .nil)) (.lit 1) .litTy :=
  .primCompute (p := toLit) rfl rfl ⟨⟨trivial, trivial⟩, trivial⟩ trivial trivial
    (.cons ((con_typed 1 (by decide)).extend (.operation toLit rfl)) .nil) .litTy .lit

/-- the table result is related to the literal in the model. -/
theorem toLit_related (R : Runtime) :
    Related extended R .litTy (.prim 0 (.cons (.con 0 0 1 .nil .nil) .nil)) (.lit 1) :=
  Interprets.equality (extended_model R) toLit_true

/-- the kernel claims for the booleans with the table. -/
theorem extended_kernel : PureKernel extended :=
  extended_ordered.plain_pureKernel extended_plain emptyRun

end LambdaP.Full.PlainExamples
