/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.LiteralPure
import LambdaP.Full.Examples
import LambdaP.Run

/-!
# a tree with a function from the literals, folded by a recursor

the family `wFamily k` has a leaf and a node whose only field is a function from the literals to
the family, a W type. the mark `k` of its binder says whether the argument of the function is
retained at run time. with a retained binder the runtime value of the field is a closure and the
recursion hypothesis is a closure which calls the recursor on the result of the field at a literal
argument. with an omitted binder the runtime value of the field is the child itself and the
hypothesis calls the recursor on it. the fold sends a leaf to 7 and a node to the fold of the value
of its function at the literal 0.
-/

namespace LambdaP.Full.WExamples

open LambdaP.Full.Examples

/-- the tree with a function field whose binder has the mark `k`. -/
def wFamily (k : Bool) : Family :=
  ⟨[], 0, [⟨[], [⟨[], .nil⟩, ⟨[.recursive true [(k, .litTy)] 0 .nil], .nil⟩]⟩]⟩

/-- the signature with the tree. -/
def sig (k : Bool) : Signature := Signature.empty.family 0 (wFamily k)

/-- the trees. -/
abbrev W : Tm := .data 0 0 .nil .nil

/-- the leaf. -/
abbrev leaf : Tm := .con 0 0 0 .nil .nil

/-- the node of a function. -/
abbrev node (g : Tm) : Tm := .con 0 0 1 .nil (.cons g .nil)

/-- the constant function which returns the leaf. -/
abbrev thunk (k : Bool) : Tm := .lam k .litTy leaf

/-- the motive is constant. -/
abbrev motive : Tm := .lam true W .litTy

/-- the method for a node applies the recursion hypothesis to the literal zero. -/
abbrev succMethod (k : Bool) : Tm :=
  .lam true (.pi k .litTy W)
    (.lam true (.pi k .litTy (.app true motive (.app k (.var 1) (.var 0))))
      (.app k (.var 0) (.lit 0)))

/-- the fold of a tree. -/
abbrev fold (k : Bool) (t : Tm) : Tm :=
  .elim 0 0 .nil (.cons motive .nil) (.cons (.lit 7) (.cons (succMethod k) .nil)) .nil t

/-- the closed definition: the fold of the node of the constant function. -/
abbrev body (k : Bool) : Tm := fold k (node (thunk k))

/-- the tree is checked in every signature. -/
theorem checked (k : Bool) (S : Signature) : (wFamily k).Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, wFamily]; intros; assumption
  · intro Δ t d
    cases d with
    | index m h => simp [wFamily] at m; subst m; exact no_split h
    | ordinary m c h =>
        simp [wFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact no_split h
        · obtain ⟨_, eq, _⟩ := split_one h; cases eq
    | domain m c h split =>
        simp [wFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact no_split h
        · obtain ⟨rfl, eq, _⟩ := split_one h
          cases eq
          obtain ⟨rfl, rfl, _⟩ := split_one split
          exact .litTy
  · intro Δ N ix d
    cases d with
    | child m c h found =>
        simp [wFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact no_split h
        · obtain ⟨rfl, eq, _⟩ := split_one h
          cases eq
          cases found
          exact .nil
    | result m c =>
        simp [wFamily] at m; subst m; simp at c
        rcases c with rfl | rfl <;> exact .nil

/-- the trees are a type. -/
theorem w_typed (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed W (.sort 0)) :=
  (checked k _).form (f := 0) (j := 0) rfl rfl .nil .nil

/-- the leaf is a tree. -/
theorem leaf_typed (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed leaf W) :=
  .con (F := wFamily k) (C := ⟨[], .nil⟩) rfl rfl rfl .nil .nil (w_typed k Γ)

/-- the function field of the node is typed. -/
theorem thunk_typed (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed (thunk k) (.pi k .litTy W)) :=
  .lam (i := 0) (j := 0) .litTy (w_typed k _) (leaf_typed k _)

/-- the node of the constant function is a tree. -/
theorem node_typed (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed (node (thunk k)) W) :=
  .con (F := wFamily k) (C := ⟨[.recursive true [(k, .litTy)] 0 .nil], .nil⟩) rfl rfl rfl .nil
    (.cons (thunk_typed k Γ) .nil) (w_typed k Γ)

/-- the motive is a function into the first universe. -/
theorem motive_typed (k : Bool) (Γ : Ctx) :
    Judg (sig k) Γ (.typed motive (.pi true W (.sort 0))) :=
  .lam (w_typed k _) .sort .litTy

/-- the motive computes at every tree. -/
theorem at_motive {k Γ t} (h : Judg (sig k) Γ (.typed t W)) :
    Judg (sig k) Γ (.equal (.app true motive t) .litTy (.sort 0)) :=
  .beta (B := .sort 0) (w_typed k _) .sort .litTy h

/-- the type of the function field is a type. -/
theorem field_type (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed (.pi k .litTy W) (.sort 0)) :=
  .pi .litTy (w_typed k _)

/-- the type of the recursion hypothesis is a type, in the context of the field. -/
theorem hyp_type (k : Bool) (Γ : Ctx) : Judg (sig k) (.pi k .litTy W :: Γ)
    (.typed (.pi k .litTy (.app true motive (.app k (.var 1) (.var 0)))) (.sort 0)) :=
  .pi .litTy (.app (A := W) (B := .sort 0) (motive_typed k _)
    (.app (A := .litTy) (B := W) (.var (.there .here)) (.var .here)))

/-- the method for a leaf has the type of the motive at the leaf. -/
theorem leaf_method (k : Bool) (Γ : Ctx) :
    Judg (sig k) Γ (.typed (.lit 7) (.app true motive leaf)) :=
  .conv .lit (.symm (at_motive (leaf_typed k Γ)))

/-- the method for a node before conversion of its result. -/
theorem node_raw (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed (succMethod k)
    (.pi true (.pi k .litTy W)
      (.pi true (.pi k .litTy (.app true motive (.app k (.var 1) (.var 0)))) .litTy))) :=
  .lam (field_type k _) (.pi (hyp_type k _) .litTy)
    (.lam (hyp_type k _) .litTy
      (.conv (.app (A := .litTy) (B := .app true motive (.app k (.var 2) (.var 0)))
        (.var .here) .lit)
        (at_motive (.app (A := .litTy) (B := W) (.var (.there .here)) .lit))))

/-- the method for a node has the type required by the eliminator. -/
theorem node_method (k : Bool) (Γ : Ctx) : Judg (sig k) Γ (.typed (succMethod k)
    (.pi true (.pi k .litTy W)
      (.pi true (.pi k .litTy (.app true motive (.app k (.var 1) (.var 0))))
        (.app true motive (node (.var 1)))))) :=
  .conv (node_raw k Γ) (.piCong (.reflexive (field_type k _)) (.piCong (.reflexive (hyp_type k _))
    (.symm (at_motive (.con (F := wFamily k) (C := ⟨[.recursive true [(k, .litTy)] 0 .nil], .nil⟩)
      rfl rfl rfl .nil (.cons (.var (.there .here)) .nil) (w_typed k _))))))

/-- the fold is typed at the dependent result type. -/
theorem elimination {k Γ t} (h : Judg (sig k) Γ (.typed t W)) :
    Judg (sig k) Γ (.typed (fold k t) (.app true motive t)) :=
  .elim (F := wFamily k) (l := 0) (motive := motive) rfl rfl rfl .nil
    (.cons (motive_typed k _) .nil) (.cons (leaf_method k Γ) (.cons (node_method k Γ) .nil)) .nil h

/-- the fold is a literal. -/
theorem result {k Γ t} (h : Judg (sig k) Γ (.typed t W)) :
    Judg (sig k) Γ (.typed (fold k t) .litTy) :=
  .conv (elimination h) (at_motive h)

/-- the erased code with a retained binder: the field is a closure. -/
def codeKept : Expr :=
  .app (.app (.app (.glob (recName 0 0)) (.lit 7)) (.lam (.lam (.app (.var 0) (.lit 0)))))
    (.con 2 (.pair (.lam (.con 0 .nil)) .nil))

/-- the erased code with an omitted binder: the field is the child itself. -/
def codeOmitted : Expr :=
  .app (.app (.app (.glob (recName 0 0)) (.lit 7)) (.lam (.lam (.var 0))))
    (.con 2 (.pair (.con 0 .nil) .nil))

/-- the erased code of each version. -/
def code : Bool → Expr
  | true => codeKept
  | false => codeOmitted

/-- the erasure of the definition. -/
theorem erased (k : Bool) : erase (sig k) (body k) = some (code k) := by
  cases k <;> rfl

/-- the definition is checked. -/
theorem definition (k : Bool) : DefinitionChecked (sig k) .litTy (body k) :=
  ⟨trivial, by simp [Tm.Scoped], ⟨0, .litTy⟩, result (node_typed k _)⟩

/-- the definition is erasable. -/
theorem erasable (k : Bool) : Erasable (sig k) (body k) := by
  cases k <;> simp [Erasable, eraseWith, Layout.push, sig, Signature.family, Signature.empty,
    wFamily, insertAt]

/-- the program of each version. -/
def program (k : Bool) : Program :=
  ⟨(sig k).define 0 .litTy (body k), insertAt (fun _ => none) 0 (code k)⟩

/-- the program is admitted by the declaration rules. -/
theorem pure_program (k : Bool) : Pure (program k) :=
  .define (P := ⟨sig k, fun _ => none⟩) (.family .empty rfl (checked k _)) rfl (definition k)
    (erasable k) (erased k)

/-- the definition is erasable in the signature of the program. -/
theorem erasable_program (k : Bool) : Erasable (program k).sig (body k) := by
  cases k
  · exact erasable false
  · exact erasable true

/-- the tree with a retained binder is not flat. -/
theorem not_flat (k : Bool) : ¬ (wFamily k).Flat := by
  intro h
  have := h ⟨[], [⟨[], .nil⟩, ⟨[.recursive true [(k, .litTy)] 0 .nil], .nil⟩]⟩
    (by simp [wFamily]) ⟨[.recursive true [(k, .litTy)] 0 .nil], .nil⟩
    (by simp) (.recursive true [(k, .litTy)] 0 .nil) (by simp)
  simp [Arg.Flat] at this

/-- there is no table. -/
theorem no_tables (k : Bool) : NoPrimitives (program k).sig := fun _ => rfl

/-- the runtime of each version. -/
def machine (k : Bool) : Runtime := (program k).machine (fun _ _ => none)

/-- the runtime runs the program. -/
theorem runs (k : Bool) : (program k).Runs (machine k) :=
  (program k).runs _ (fun _ _ h => by cases h)

/-- the erased code runs to the literal. -/
theorem execution (k : Bool) :
    ∃ steps unfoldings, Eval (machine k) .nil (code k) steps unfoldings (.lit 7) := by
  cases k
  · obtain ⟨s, u, ran⟩ : ∃ s u, LambdaP.eval (machine false) 60 .nil (code false) =
        some (.lit 7, s, u) := ⟨_, _, rfl⟩
    exact ⟨s, u, LambdaP.eval_sound _ _ _ _ _ _ _ ran⟩
  · obtain ⟨s, u, ran⟩ : ∃ s u, LambdaP.eval (machine true) 60 .nil (code true) =
        some (.lit 7, s, u) := ⟨_, _, rfl⟩
    exact ⟨s, u, LambdaP.eval_sound _ _ _ _ _ _ _ ran⟩

/-- **realisation for the trees with a function field.** the run of the erased recursor is a
realiser of the kernel term, so the kernel term reduces to the literal which the run returns. -/
theorem fold_node (k : Bool) : Reduces (program k).sig (body k) (.lit 7) .litTy := by
  have ext : Extends (sig k) (program k).sig := Extends.define .litTy (body k) rfl
  have ty : Typed (program k).sig (body k) .litTy := (result (node_typed k _)).extend ext
  obtain ⟨_, _, ev⟩ := execution k
  have real : Real (program k).sig (machine k) .litTy (body k) (.lit 7) := by
    cases k
    · exact (pure_program false).literal_realisation (no_tables false).literal (machine false)
        (runs false) ty (erasable_program false) (erased false) ev
    · exact (pure_program true).literal_realisation (no_tables true).literal (machine true)
        (runs true) ty (erasable_program true) (erased true) ev
  obtain ⟨n, eq, red⟩ := Real.literal real
  cases eq
  exact red

/-- the pure theorem for the trees with a function field. -/
theorem sound (k : Bool) : PureTheorem (program k) (machine k) :=
  (pure_program k).pure (no_tables k).literal (machine k)

end LambdaP.Full.WExamples
