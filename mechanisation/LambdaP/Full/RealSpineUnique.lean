/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealUnique

/-!
# one runtime tuple for convertible realised arguments

the arguments of a table are first order data. two realised spines which are convertible, over
convertible base substitutions, have the same runtime tuple. the proof walks the telescope: at
each entry the two heads are convertible terms at convertible observation types, so they have one
realiser by `Real.unique`.
-/

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime}

/-- a first order type of a prefix is first order in every extension. -/
theorem FirstOrderWith.extend {k Γ A} (h : FirstOrderWith U k Γ A) (ext : Extends U S) :
    FirstOrderWith S k Γ A := by
  refine ⟨FirstOrderWith U k, ?_, h⟩
  intro Γ A hA
  rcases hA.step with eq | ⟨f, F, j, M, p, ix, found, mem, eq, fields⟩
  · exact .inl (eq.extend ext)
  · exact .inr ⟨f, F, j, M, p, ix, ext.families found, mem, eq.extend ext, fields⟩

/-- requiring every field to be retained is a stronger condition. -/
theorem FirstOrderWith.weaken {Γ A} (h : FirstOrderWith U true Γ A) : FirstOrderWith U false Γ A := by
  refine ⟨FirstOrderWith U true, ?_, h⟩
  intro Γ A hA
  rcases hA.step with eq | ⟨f, F, j, M, p, ix, found, mem, eq, fields⟩
  · exact .inl eq
  · refine .inr ⟨f, F, j, M, p, ix, found, mem, eq, fun C hC before a after e => ?_⟩
    obtain ⟨_, kept⟩ := fields C hC before a after e
    exact ⟨(fun nope => by cases nope), kept⟩

/-- the entries of a telescope are types over the entries before them, and are observation types
there. -/
def ObsArgs (S : Signature) (Γ : Ctx) (ts : List Tm) : Prop :=
  ∀ before A after, ts = before ++ A :: after →
    (∃ i, Judg S (before.reverse ++ Γ) (.typed A (.sort i))) ∧
      FirstOrderWith S false (before.reverse ++ Γ) A

/-- the tail of an observation telescope. -/
theorem ObsArgs.tail {Γ A ts} (h : ObsArgs S Γ (A :: ts)) : ObsArgs S (A :: Γ) ts := by
  intro before B after e
  have out := h (A :: before) B after (by rw [e]; rfl)
  rw [List.reverse_cons, List.append_assoc] at out
  exact out

/-- the head of an observation telescope. -/
theorem ObsArgs.head {Γ A ts} (h : ObsArgs S Γ (A :: ts)) :
    (∃ i, Judg S Γ (.typed A (.sort i))) ∧ FirstOrderWith S false Γ A :=
  h [] A ts rfl

/-- a telescope of a checked table is an observation telescope in every extension. -/
theorem ObsArgs.ofFirstOrder {ts : List Tm} (h : ∀ before A after, ts = before ++ A :: after →
    (∃ i, Judg U before.reverse (.typed A (.sort i))) ∧ FirstOrder U before.reverse A)
    (ext : Extends U S) : ObsArgs S [] ts := by
  intro before A after e
  rw [List.append_nil]
  obtain ⟨⟨i, d⟩, fo⟩ := h before A after e
  exact ⟨⟨i, d.extend ext⟩, (fo.weaken).extend ext⟩

variable {σ τ : Sub} {Γ : Ctx}

/-- **convertible realised spines have one runtime tuple**, over convertible base substitutions. -/
theorem Values.unique {ts : List Tm} {a a' : Tm} {v v' : Val} (sig : Ordered S)
    (model : Interprets S S R) (obs : ObsArgs S Γ ts) (wf : Formed S Γ)
    (left : SubTyped S σ Γ []) (right : SubTyped S τ Γ []) (same : SubEqual S σ τ Γ [])
    (h : Values S R (bound ts) σ a v) (h' : Values S R (bound ts) τ a' v')
    (eq : Judg S [] (.fieldsEqual a a' (bound ts) σ)) : v = v' := by
  induction ts generalizing Γ σ τ a a' v v' with
  | nil => cases h; cases h'; rfl
  | cons A ts ih =>
    cases h with
    | @cons _ _ _ x s w rest ty real tail =>
      cases h' with
      | @cons _ _ _ x' s' w' rest' ty' real' tail' =>
        cases eq with
        | consEq head more =>
          obtain ⟨⟨i, form⟩, fo⟩ := obs.head
          have types : Equal S (A.subst σ) (A.subst τ) (.sort i) := form.functional left same
          have real'' : Real S R (A.subst σ) x' w' := real'.convert model types.symm
          have ty'' : Typed S x' (A.subst σ) := .conv ty' types.symm
          have moved : Real S R (A.subst σ) x' w := real.equal model head
          have obsA : Obs S (A.subst σ) := ⟨Γ, A, σ, wf, left, fo, rfl⟩
          have one : w = w' := Real.unique sig model obsA ty'' moved real''
          have next := ih obs.tail (wf.cons form) (left.cons ty) (right.cons ty')
            (same.cons head) tail tail' more
          rw [one, next]

end LambdaP.Full
