/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Prefixes

/-!
# scoping in open judgements
-/

namespace LambdaP.Full

/-- explicit branches occupy only a finite initial segment of the literals. -/
theorem Tm.fresh (bs : Tm) : ∃ n, ∀ m, n ≤ m → bs.find m = none := by
  induction bs with
  | branch v b rest _ ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨max n (v + 1), fun m hm => ?_⟩
      rw [Tm.find, ite_eq_right (by omega)]
      exact h _ (by omega)
  | _ => exact ⟨0, fun _ _ => rfl⟩

/-- a branch table is scoped if each selectable branch is scoped. -/
theorem Tm.IsBranches.scoped {bs : Tm} {n} (h : bs.IsBranches)
    (bodies : ∀ v b, bs.find v = some b → b.Scoped n) : bs.Scoped n := by
  induction bs with
  | nil => trivial
  | branch v b rest _ ih =>
      refine ⟨bodies v b (by simp [Tm.find]), ih h.2 ?_⟩
      intro w a f
      have ne : v ≠ w := by
        intro e
        subst w
        rw [h.1] at f
        cases f
      exact bodies w a (by simp [Tm.find, ne, f])
  | _ => exact h.elim

/-- a variable belongs to the context. -/
theorem Lookup.bound {Γ n A} (v : Lookup Γ n A) : n < Γ.length := by
  induction v with
  | here => simp
  | there _ ih => exact Nat.succ_lt_succ ih

/-- typing scopes both single terms and spines. -/
def InScope (Γ : Ctx) : Form → Prop
  | .typed t _ | .fields t _ _ => t.Scoped Γ.length
  | _ => True

/-- typing excludes free variables beyond the context, even in annotations
and branches that do not run. -/
theorem Judg.inScope {S Γ J} (h : Judg S Γ J) : InScope Γ J := by
  induction h <;> simp only [InScope, Tm.Scoped, List.length_cons] at *
  case var v => exact v.bound
  case litCase branches _ _ _ _ p bs d s =>
    obtain ⟨n, hn⟩ := Tm.fresh _
    exact ⟨p, branches.scoped bs, d n (hn n (Nat.le_refl _)), s⟩
  case call fits _ ih => exact (apps_scoped fits.isSpine ih).2
  all_goals first | trivial | (repeat' first | assumption | constructor)

/-- a typed term is scoped. -/
theorem Judg.scoped {S Γ t A} (h : Judg S Γ (.typed t A)) : t.Scoped Γ.length :=
  h.inScope

/-- a typed spine is scoped. -/
theorem Judg.fields_scoped {S Γ t es b} (h : Judg S Γ (.fields t es b)) :
    t.Scoped Γ.length := h.inScope

end LambdaP.Full
