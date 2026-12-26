/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Open.InterpLaws

/-!
# the checks of a place and of its tables

the interpretation needs the declaration checks, a formed context and typed entries in the tables.
it does not need a total table.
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

/-- the declarations are checked and the context is formed. -/
structure Ground (S : Place) : Prop where
  tables : CheckedTables S
  formed : Formed S S.ctx

/-- a table with typed entries, with no totality. -/
structure TypedTable (S : Signature) (p : Primitive) : Prop where
  args : ∀ before t after, p.args = before ++ t :: after →
    ∃ i, Judg S before.reverse (.typed t (.sort i))
  result : ∃ i, Judg S p.args.reverse (.typed p.result (.sort i))
  entries : ∀ key out, p.table key = some out → ∃ a : Tm, a.skeleton = some key ∧
    a.Scoped 0 ∧ out.Scoped 0 ∧ Judg S [] (.fields a (bound p.args) blank) ∧
    Judg S [] (.typed out (p.result.instSpine a))

/-- a checked table is a typed table. -/
theorem TypedTable.of {S : Signature} {p : Primitive} (h : p.Checked S) : TypedTable S p where
  args before t after e := (h.args before t after e).1
  result := h.result.1
  entries key out e := by
    obtain ⟨a, _, _, k, ca, ty, d, co⟩ := h.entries key out e
    exact ⟨a, k, ca.closed.1, co.closed.1, ty, d⟩

end LambdaP.Full.Open
