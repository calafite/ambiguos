/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Environment
import LambdaP.Full.RegularExamples

/-!
# a primitive on a parameterised singleton

the table is total on all canonical inputs in the declaration prefix.
after the operation, a transparent name is added for the literal parameter.
conversion can unfold the name but deep reduction keeps the raw parameter.
-/

namespace LambdaP.Full.PrimitiveAlias

/-- one parameter and one constructor with no fields. -/
def singleton : Family := ⟨[.litTy], 0, [⟨[], [⟨[], .nil⟩]⟩]⟩

/-- a single argument. -/
abbrev one (x : Tm) : Tm := .cons x .nil

/-- the family at the literal zero. -/
abbrev carrier : Tm := .data 0 0 (one (.lit 0)) .nil

/-- the constructor with an explicit parameter. -/
abbrev node (x : Tm) : Tm := .con 0 0 0 (one x) .nil

/-- the type and its constructor precede the primitive. -/
def base : Signature := Signature.empty.family 0 singleton

/-- the family has no recursive occurrences. -/
theorem singleton_checked (S : Signature) : singleton.Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ ?_ (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, singleton]
  · intro before t after split
    obtain ⟨rfl, rfl, _⟩ := Examples.split_one split
    exact .litTy
  · intro Δ t d
    cases d with
    | index m h => simp [singleton] at m; subst m; exact Examples.no_split h
    | ordinary m c h | domain m c h _ =>
        simp [singleton] at m; subst m; simp at c; subst c; exact Examples.no_split h
  · intro Δ N ix d
    cases d with
    | child m c h _ =>
        simp [singleton] at m; subst m; simp at c; subst c; exact Examples.no_split h
    | result m c =>
        simp [singleton] at m; subst m; simp at c; subst c; exact .nil

/-- the carrier is a type. -/
theorem carrier_typed {S : Signature} (found : S.families 0 = some singleton) :
    Typed S carrier (.sort 0) :=
  (singleton_checked S).form found rfl (.cons .lit .nil) .nil

/-- the parameter is dropped and there are no fields to inspect. -/
theorem first_order : FirstOrder base [] carrier := by
  intro n
  cases n with
  | zero => trivial
  | succ =>
      refine .inr ⟨0, singleton, 0, ⟨[], [⟨[], .nil⟩]⟩, one (.lit 0), .nil,
        rfl, rfl, .reflexive (carrier_typed rfl), ?_⟩
      intro C mem before a after split
      simp at mem
      subst C
      exact Examples.no_split split

/-- the exact domain at the time the table is checked. -/
def Input (a : Tm) : Prop :=
  (∃ v, Canonical base true a v) ∧ Judg base [] (.fields a (bound [carrier]) blank)

/-- a constant answer on the whole required domain. -/
noncomputable def op : Primitive := by
  classical
  exact ⟨[carrier], .litTy, fun a => if Input a then some (.lit 7) else none⟩

/-- the kernel equation at every required input. -/
theorem entry {a} (h : Input a) : op.table a = some (.lit 7) := by
  simp [op, h]

/-- totality, typing and agreement with the constant runtime answer. -/
theorem checked : op.Checked base where
  args := by
    intro before t after split
    obtain ⟨rfl, rfl, _⟩ := Examples.split_one split
    exact ⟨⟨0, carrier_typed rfl⟩, first_order⟩
  result := ⟨⟨0, .litTy⟩, Tables.literal _ _⟩
  total := fun _ _ tree typed => ⟨_, entry ⟨⟨_, tree⟩, typed⟩⟩
  entries := by
    refine ⟨fun _ => .lit 7, ?_⟩
    intro a out e
    by_cases h : Input a
    · rw [entry h] at e
      cases e
      exact ⟨h.1, h.2, .lit, fun _ _ => .lit⟩
    · simp [op, h] at e

/-- the alias is defined after the primitive. -/
noncomputable def program : Program :=
  ⟨(base.operation 0 op).define 0 .litTy (.lit 0), insertAt (fun _ => none) 0 (.lit 0)⟩

/-- all three declarations are accepted, including their runtime checks. -/
theorem pure_program : Pure program :=
  .define (.operation (.family .empty rfl (singleton_checked _)) rfl checked)
    rfl ⟨trivial, trivial, ⟨0, .litTy⟩, .lit⟩ trivial rfl

/-- the input that uses the literal directly is available at declaration time. -/
theorem original : Input (one (node (.lit 0))) := by
  have ctor : Typed base (node (.lit 0)) carrier :=
    .con (F := singleton) (C := ⟨[], .nil⟩) rfl rfl rfl (.cons .lit .nil) .nil
      (carrier_typed rfl)
  exact ⟨⟨_, .cons (.con (F := singleton) (C := ⟨[], .nil⟩) rfl rfl rfl
    (by simp) ⟨trivial, trivial⟩ trivial .nil) .nil⟩, .cons ctor .nil⟩

/-- the later name cannot occur as a typed parameter in the earlier signature. -/
theorem missing_name {Γ A} : ¬ Judg base Γ (.typed (.const 0) A) := by
  intro h
  generalize e : Form.typed (.const 0) A = J at h
  induction h generalizing A <;> cases e
  case const found => cases found
  case conv => solve_by_elim

/-- generation exposes the unavailable parameter even after conversion. -/
theorem missing_node {Γ A} : ¬ Judg base Γ (.typed (node (.const 0)) A) := by
  intro h
  generalize e : Form.typed (node (.const 0)) A = J at h
  induction h generalizing A <;> cases e
  case con _ _ _ params _ _ _ _ _ =>
    generalize eq : bound _ = es at params
    cases params with
    | cons d _ => exact missing_name d
  case conv => solve_by_elim

/-- every table checked in the earlier signature must omit this input,
since each entry must be typed there. -/
theorem prefix_omits {p : Primitive} (h : p.Checked base) :
    p.table (one (node (.const 0))) = none := by
  cases e : p.table (one (node (.const 0))) with
  | none => rfl
  | some out =>
      obtain ⟨_, entries⟩ := h.entries
      have args := (entries _ _ e).2.1
      generalize eq : bound _ = es at args
      cases args with
      | cons d _ => exact (missing_node d).elim

/-- there is no table entry at this raw syntax. -/
theorem missing_entry : op.table (one (node (.const 0))) = none := prefix_omits checked

/-- the primitive call with an aliased parameter. -/
abbrev call : Tm := .prim 0 (one (node (.const 0)))

/-- the parameter converts to zero in the extended signature. -/
theorem alias_eq : Equal program.sig (.const 0) (.lit 0) .litTy :=
  .unfold (body := .lit 0) rfl trivial trivial .litTy .lit

/-- the two constructor trees are judgementally equal. -/
theorem node_eq : Equal program.sig (node (.lit 0)) (node (.const 0)) carrier :=
  .conCong (F := singleton) (C := ⟨[], .nil⟩) rfl rfl rfl
    (.consEq (.symm alias_eq) .nilEq) .nilEq (carrier_typed rfl)

/-- this input is canonical and typed in the extension. -/
theorem later_input :
    Canonical program.sig true (one (node (.const 0))) (.pair (.con 0 .nil) .nil) ∧
    Judg program.sig [] (.fields (one (node (.const 0))) (bound op.args) blank) :=
  ⟨.cons (.con (F := singleton) (C := ⟨[], .nil⟩) rfl rfl rfl
    (by simp) ⟨trivial, trivial⟩ trivial .nil) .nil,
    .cons (node_eq.endpoints pure_program.ordered .nil).2.1 .nil⟩

/-- the original table fails totality in the extension. -/
theorem not_total : ¬ op.Checked program.sig := by
  intro h
  obtain ⟨_, e⟩ := h.total _ _ later_input.1 later_input.2
  rw [missing_entry] at e
  cases e

/-- this call is typed and converts to the kernel answer. -/
theorem converts : Equal program.sig call (.lit 7) .litTy := by
  have congr : Equal program.sig (.prim 0 (one (node (.lit 0)))) call .litTy :=
    .primCong (p := op) rfl (.consEq node_eq .nilEq) .litTy
  exact .trans (.symm congr) (.primCompute (p := op) rfl (entry original)
    ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ trivial trivial
    (.cons (node_eq.endpoints pure_program.ordered .nil).1 .nil) .litTy .lit)

/-- the typing judgement uses only the existing kernel rules. -/
theorem typed : Typed program.sig call .litTy :=
  (converts.endpoints pure_program.ordered .nil).1

/-- deep reduction leaves the parameter unchanged. -/
theorem stuck {t} : ¬ Red program.sig .step call t := by
  intro step
  cases step with
  | prim found deep lookup =>
      have opFound : program.sig.primitives 0 = some op := rfl
      rw [opFound] at found
      cases found
      have eq := deep.deterministic program.sig (.deepCons (.deepCon .deepNil) .deepNil)
      rw [eq, missing_entry] at lookup
      cases lookup

/-- the semantic literal test fails even for self relation. -/
theorem unrelated (R : Runtime) : ¬ Related program.sig R .litTy call call := by
  intro h
  obtain ⟨n, red, _⟩ := (h.atMeaning (lit_meaning _ _)).2.2.2
  cases red.1 with
  | step step _ => exact stuck step

/-- the runtime table sees the tag and the empty field list. -/
def delta : Nat → Val → Option Val
  | 0, .pair (.con 0 .nil) .nil => some (.lit 7)
  | _, _ => none

/-- the runtime derived from the program and the single required entry. -/
noncomputable def runtime := program.machine delta

/-- the table restriction uses the original input tree. -/
theorem runs : program.Runs runtime := by
  apply program.runs
  intro o p found v w e
  unfold delta at e
  split at e
  · cases e
    have declared : program.sig.primitives 0 = some op := rfl
    rw [declared] at found
    cases found
    exact ⟨one (node (.lit 0)), .lit 7,
      .cons (.con (F := singleton) (C := ⟨[], .nil⟩) rfl rfl rfl (by simp)
        ⟨trivial, trivial⟩ trivial .nil) .nil, entry original, .lit⟩
  · cases e

/-- the parameter is absent from the erased primitive call. -/
theorem erasure : erase program.sig call =
    some (.prim 0 (.pair (.con 0 .nil) .nil)) := rfl

/-- the erased computation returns the same literal as typed conversion. -/
theorem execution : ∃ e, erase program.sig call = some e ∧ Eval runtime .nil e 1 0 (.lit 7) :=
  ⟨_, erasure, .prim (s := 0) (u := 0) (.pair (.con .nil) .nil)
    (.pair (.con .nil) .nil) rfl⟩

/-- even the closed literal instance of the proposed fundamental lemma
fails for the current interpretation of literals. -/
theorem counterexample :
    ¬ (∀ (P : Program) (R : Runtime), Pure P → P.Runs R →
      ∀ t, Typed P.sig t .litTy → Erasable P.sig t →
        ∃ i T, Meaning P.sig R i .litTy T ∧ El P.sig T .litTy t t) := by
  intro all
  exact unrelated runtime
    (all program runtime pure_program runs call typed (by simp [Erasable]))

/-- the same failure under the empty closing substitution. -/
theorem empty_instance :
    Env program.sig runtime [] Tm.var Tm.var ∧
    Typed program.sig call .litTy ∧
    ¬ Related program.sig runtime (Tm.litTy.subst Tm.var)
      (call.subst Tm.var) (call.subst Tm.var) :=
  ⟨.nil, typed, by rw [Tm.subst_var, Tm.subst_var]; exact unrelated runtime⟩

/-- the alias itself has a literal witness. -/
theorem alias_related : Related program.sig runtime .litTy (.const 0) (.lit 0) := by
  have d := CheckedPair.ofEq pure_program.ordered alias_eq
  exact d.related (lit_meaning _ _)
    ⟨0, ⟨.step (.unfold (A := .litTy) rfl) (.refl _), .lit, alias_eq⟩, .refl .lit⟩

/-- the two closing substitutions differ at the newest variable. -/
theorem alias_env : Env program.sig runtime [.litTy]
    (Sub.cons (.const 0) blank) (Sub.cons (.lit 0) blank) := by
  have ty : CheckedPair program.sig (.sort 0) .litTy .litTy :=
    ⟨.litTy, .litTy, .reflexive .litTy⟩
  exact Env.push .nil ⟨0, .litTy⟩
    (ty.types (lit_meaning _ _) (lit_meaning _ _)) alias_related

/-- the variable rule and syntactic instantiation agree on this pair. -/
theorem alias_lookup : Related program.sig runtime .litTy (.const 0) (.lit 0) ∧
    CheckedPair program.sig .litTy (.const 0) (.lit 0) := by
  have left := alias_env.left
  refine ⟨Env.variable left alias_env .here, ?_⟩
  have out := Judg.instances (.reflexive (.var (Lookup.here (A := .litTy))))
    pure_program.ordered left alias_env
  exact out

end LambdaP.Full.PrimitiveAlias
