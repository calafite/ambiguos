/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Scope

/-!
# instantiating telescopes and transporting their entries
-/

namespace LambdaP.Full

variable {S : Signature} {Γ Δ : Ctx} {σ τ : Sub}

/-- a substitution out of the empty context needs no checks. -/
theorem SubTyped.empty : SubTyped S σ [] Γ := fun _ _ h => by cases h

/-- equality of empty substitutions. -/
theorem SubEqual.empty : SubEqual S σ τ [] Γ := fun _ _ h => by cases h

/-- identity on the context. -/
theorem SubTyped.identity : SubTyped S Tm.var Γ Γ := by
  intro i A h
  rw [Tm.subst_var]
  exact .var h

/-- equality of identical substitutions. -/
theorem SubTyped.refl (h : SubTyped S σ Δ Γ) : SubEqual S σ σ Δ Γ :=
  fun _ _ v => .reflexive (h _ _ v)

/-- extend a substitution by one typed term. -/
theorem SubTyped.cons {a A} (h : SubTyped S σ Δ Γ)
    (ha : Judg S Γ (.typed a (A.subst σ))) : SubTyped S (Sub.cons a σ) (A :: Δ) Γ := by
  intro i T v
  cases v with
  | here => rw [Tm.shift_subst_cons]; exact ha
  | there w => rw [Tm.shift_subst_cons]; exact h _ _ w

/-- extend a substitution equality by one typed equality. -/
theorem SubEqual.cons {a b A} (h : SubEqual S σ τ Δ Γ)
    (e : Judg S Γ (.equal a b (A.subst σ))) :
    SubEqual S (Sub.cons a σ) (Sub.cons b τ) (A :: Δ) Γ := by
  intro i T v
  cases v with
  | here => rw [Tm.shift_subst_cons]; exact e
  | there w => rw [Tm.shift_subst_cons]; exact h _ _ w

/-- a single typed argument gives a substitution. -/
theorem Judg.single {a A} (d : Judg S Γ (.typed a A)) :
    SubTyped S (Sub.cons a Tm.var) (A :: Γ) Γ :=
  SubTyped.identity.cons (by rw [Tm.subst_var]; exact d)

/-- a single equal argument gives equal substitutions. -/
theorem Judg.singleEq {a b A} (d : Judg S Γ (.equal a b A)) :
    SubEqual S (Sub.cons a Tm.var) (Sub.cons b Tm.var) (A :: Γ) Γ :=
  SubTyped.identity.refl.cons (by rw [Tm.subst_var]; exact d)

/-- equal arguments yield convertible result types. -/
theorem IsType.instEq {a b A B} (family : IsType S (A :: Γ) B)
    (da : Judg S Γ (.typed a A)) (e : Judg S Γ (.equal a b A)) :
    ∃ i, Judg S Γ (.equal (B.inst a) (B.inst b) (.sort i)) := by
  obtain ⟨i, d⟩ := family
  exact ⟨i, d.functional da.single e.singleEq⟩

/-- the context after the binding entries of the telescope. -/
def endCtx : Ctx → List Entry → Ctx
  | Δ, [] => Δ
  | Δ, e :: es => endCtx (if e.binds then e.type :: Δ else Δ) es

/-- the declarations of a telescope are types in their respective contexts. -/
inductive Valid (S : Signature) : Ctx → List Entry → Prop where
  | nil {Δ : Ctx} : Valid S Δ []
  | cons {Δ : Ctx} {e : Entry} {es} : IsType S Δ e.type →
      Valid S (if e.binds then e.type :: Δ else Δ) es → Valid S Δ (e :: es)

/-- an ordinary telescope extends the context in reverse order. -/
theorem endCtx_bound (Δ ts) : endCtx Δ (bound ts) = ts.reverse ++ Δ := by
  induction ts generalizing Δ with
  | nil => rfl
  | cons t ts ih =>
      rw [List.reverse_cons, List.append_assoc]
      exact ih (t :: Δ)

/-- the substitution of an ordinary telescope binds every entry. -/
theorem fieldSub_bound {s ts} (d : Judg S Γ (.fields s (bound ts) σ)) :
    fieldSub (bound ts) s σ = s.spineSub σ := by
  induction ts generalizing s σ with
  | nil => cases d; rfl
  | cons t ts ih => cases d with | cons _ rest => exact ih rest

/-- a typed spine extends a typed substitution. -/
theorem Judg.fields_sub {s es} (d : Judg S Γ (.fields s es σ)) (h : SubTyped S σ Δ Γ) :
    SubTyped S (fieldSub es s σ) (endCtx Δ es) Γ := by
  induction es generalizing s σ Δ with
  | nil => cases d; exact h
  | cons e es ih =>
      cases d with
      | cons a rest =>
          apply ih rest
          cases e with
          | mk k A bind =>
            cases bind
            · exact h
            · exact h.cons a

/-- the spine of arguments for a bound telescope acts by substitution. -/
theorem Judg.bound_sub {s ts} (d : Judg S Γ (.fields s (bound ts) σ))
    (h : SubTyped S σ Δ Γ) : SubTyped S (s.spineSub σ) (ts.reverse ++ Δ) Γ := by
  rw [← endCtx_bound, ← fieldSub_bound d]
  exact d.fields_sub h

/-- an equality of spines extends an equality of substitutions. -/
theorem Judg.fields_subEq {s t es} (d : Judg S Γ (.fieldsEqual s t es σ))
    (h : SubEqual S σ τ Δ Γ) :
    SubEqual S (fieldSub es s σ) (fieldSub es t τ) (endCtx Δ es) Γ := by
  induction es generalizing s t σ τ Δ with
  | nil => cases d; exact h
  | cons e es ih =>
      cases d with
      | consEq a rest =>
          cases e with
          | mk k A bind =>
            cases bind
            · exact ih rest h
            · exact ih rest (h.cons a)

/-- ordinary argument equality extends the equality of the two bases. -/
theorem Judg.bound_subEq {s t ts} (d : Judg S Γ (.fieldsEqual s t (bound ts) σ))
    (h : SubEqual S σ τ Δ Γ) :
    SubEqual S (s.spineSub σ) (t.spineSub τ) (ts.reverse ++ Δ) Γ := by
  induction ts generalizing s t σ τ Δ with
  | nil => cases d; exact h
  | cons a ts ih =>
      cases d with
      | consEq e rest =>
          rw [List.reverse_cons, List.append_assoc]
          have out := ih rest (h.cons e)
          exact out

/-- both spines are typed, the second over any equal base. -/
def Sides (S : Signature) (Γ : Ctx) (s t : Tm) (es : List Entry) (σ : Sub) : Prop :=
  Judg S Γ (.fields s es σ) ∧
  ∀ {Δ τ}, Valid S Δ es → SubTyped S σ Δ Γ → SubEqual S σ τ Δ Γ →
    Judg S Γ (.fields t es τ)

/-- the empty spines satisfy the transport condition. -/
theorem Sides.nil : Sides S Γ .nil .nil [] σ := ⟨.nil, fun _ _ _ => .nil⟩

/-- the right entry is first converted to its type at the new base.
only a binding entry changes the substitutions for the tail. -/
theorem Sides.cons {e es a b s t} (eq : Judg S Γ (.equal a b (e.type.subst σ)))
    (da : Judg S Γ (.typed a (e.type.subst σ))) (db : Judg S Γ (.typed b (e.type.subst σ)))
    (tail : Sides S Γ s t es (if e.binds then Sub.cons a σ else σ)) :
    Sides S Γ (.cons a s) (.cons b t) (e :: es) σ := by
  refine ⟨.cons da tail.1, ?_⟩
  intro Δ τ valid h r
  cases valid with
  | cons ty rest =>
      obtain ⟨i, d⟩ := ty
      refine .cons (.conv (i := i) db (d.functional h r)) ?_
      cases e with
      | mk k A bind =>
          cases bind
          · exact tail.2 rest h r
          · exact tail.2 rest (h.cons da) (r.cons eq)

/-- pointwise formation implies validity of an ordinary telescope. -/
theorem Valid.bound {ts : List Tm}
    (types : ∀ before t after, ts = before ++ t :: after →
      IsType S (before.reverse ++ Δ) t) : Valid S Δ (bound ts) := by
  induction ts generalizing Δ with
  | nil => exact .nil
  | cons t ts ih =>
      refine .cons (types [] t ts rfl) (ih (Δ := t :: Δ) ?_)
      intro before u after split
      have h := types (t :: before) u after (by rw [split]; rfl)
      rw [List.reverse_cons, List.append_assoc] at h
      exact h

/-- all parameters of a checked family form a valid telescope. -/
theorem Family.Checked.params {F} (h : Family.Checked S F) : Valid S [] (bound F.params) := by
  cases h with
  | intro _ pars _ _ _ =>
      apply Valid.bound
      intro before t after split
      rw [List.append_nil]
      exact ⟨_, pars _ _ _ split⟩

/-- the indices form a valid telescope over the parameters. -/
theorem Family.Checked.indices {F M} (h : Family.Checked S F) (mem : M ∈ F.members) :
    Valid S F.params.reverse (bound M.indices) := by
  cases h with
  | intro _ _ _ types _ =>
      exact .bound fun _ _ _ split => ⟨_, types _ _ (.index mem split)⟩

end LambdaP.Full
