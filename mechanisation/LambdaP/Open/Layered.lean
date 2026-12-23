/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.InterpLaws

/-!
# signatures without totality

a layered signature has the checks of an ordered one, except that a table may lack entries and its
argument types are arbitrary. every ordered signature is layered. a name with an empty table acts
as a variable of its type.
-/

set_option autoImplicit false

namespace LambdaP.Full

/-- both sides of a typed equality have its type, given the checks of the declarations. -/
theorem Judg.ends {S : Signature} {Γ : Ctx} {t u A : Tm} (d : Judg S Γ (.equal t u A))
    (sig : CheckedTables S) (wf : Formed S Γ) :
    Judg S Γ (.typed t A) ∧ Judg S Γ (.typed u A) ∧ IsType S Γ A :=
  d.presupposition sig wf

/-- the type of a typed term is a type, given the checks of the declarations. -/
theorem Judg.typeOf {S : Signature} {Γ : Ctx} {t A : Tm} (d : Judg S Γ (.typed t A))
    (sig : CheckedTables S) (wf : Formed S Γ) : IsType S Γ A :=
  d.presupposition sig wf

end LambdaP.Full

namespace LambdaP.Full.Open

/-- a table with typed entries, with no totality. -/
structure TypedTable (S : Signature) (p : Primitive) : Prop where
  args : ∀ before t after, p.args = before ++ t :: after →
    ∃ i, Judg S before.reverse (.typed t (.sort i))
  result : ∃ i, Judg S p.args.reverse (.typed p.result (.sort i))
  entries : ∀ key out, p.table key = some out → ∃ a : Tm, a.skeleton = some key ∧
    a.Scoped 0 ∧ out.Scoped 0 ∧ Judg S [] (.fields a (bound p.args) blank) ∧
    Judg S [] (.typed out (p.result.instSpine a))

/-- signatures in declaration order, with typed tables which may be partial. -/
inductive Layered : Signature → Prop where
  | empty : Layered .empty
  | family {S f F} : Layered S → S.families f = none → F.Checked S → Layered (S.family f F)
  | operation {S o p} : Layered S → S.primitives o = none → TypedTable S p →
      Layered (S.operation o p)
  | define {S g A body} : Layered S → S.definitions g = none → DefinitionChecked S A body →
      Layered (S.define g A body)

variable {S : Signature} {p : Primitive}

/-- a total table is a typed table. -/
theorem TypedTable.of (h : p.Checked S) : TypedTable S p where
  args before t after e := (h.args before t after e).1
  result := h.result.1
  entries key out e := by
    obtain ⟨a, _, _, k, ca, ty, d, co⟩ := h.entries key out e
    exact ⟨a, k, ca.closed.1, co.closed.1, ty, d⟩

/-- every ordered signature is layered. -/
theorem Layered.of (h : Ordered S) : Layered S := by
  induction h with
  | empty => exact .empty
  | family _ fresh check ih => exact .family ih fresh check
  | operation _ fresh check ih => exact .operation ih fresh (.of check)
  | define _ fresh check ih => exact .define ih fresh check

/-- the declaration checks hold in the final signature. -/
theorem Layered.checked (h : Layered S) : CheckedTables S := by
  induction h with
  | empty => exact ⟨fun e => (by cases e), fun e => by cases e⟩
  | @family S f F _ fresh chk ih =>
      have ext := Extends.family F fresh
      constructor
      · intro i I found
        change insertAt _ _ _ _ = _ at found
        unfold insertAt at found
        split at found
        · cases found; exact chk.extend ext
        · exact (ih.family found).extend ext
      · intro o p found a b c e
        obtain ⟨i, d⟩ := ih.arguments found a b c e
        exact ⟨i, d.extend ext⟩
  | @operation S o p _ fresh chk ih =>
      have ext := Extends.operation p fresh
      refine ⟨fun found => (ih.family found).extend ext, ?_⟩
      intro i q found a b c e
      suffices t : IsType S a.reverse b from ⟨t.choose, t.choose_spec.extend ext⟩
      change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · cases found; exact chk.args a b c e
      · exact ih.arguments found a b c e
  | @define S g A b _ fresh _ ih =>
      have ext := Extends.define A b fresh
      refine ⟨fun found => (ih.family found).extend ext, ?_⟩
      intro o p found a t c e
      obtain ⟨i, d⟩ := ih.arguments found a t c e
      exact ⟨i, d.extend ext⟩

end LambdaP.Full.Open
