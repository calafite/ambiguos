/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.ShallowPure
import LambdaP.Full.Examples

/-!
# a record with an erased field, projected by a recursor

the family `tagged` has one constructor with an omitted literal and a retained literal. the
projection of the retained literal is an elimination, so its erasure is a recursor body which
reads only the retained tuple. the realisation theorem for direct families applies to it and
turns the run of the erased code into a conversion of the kernel term.
-/

namespace LambdaP.Full.DirectExamples

/-- the record with an omitted tag and a retained number. -/
def tagged : Family :=
  ⟨[], 0, [⟨[], [⟨[.ordinary false .litTy, .ordinary true .litTy], .nil⟩]⟩]⟩

/-- the record type. -/
abbrev D : Tm := .data 0 0 .nil .nil

/-- a record with the given tag and number. -/
abbrev mk (a b : Nat) : Tm := .con 0 0 0 .nil (.cons (.lit a) (.cons (.lit b) .nil))

/-- the signature with the record. -/
def S : Signature := Signature.empty.family 0 tagged

/-- the motive is constant at the literals. -/
abbrev motive : Tm := .lam true D .litTy

/-- the method ignores the omitted tag and returns the number. -/
abbrev method : Tm := .lam false .litTy (.lam true .litTy (.var 0))

/-- the projection of the number of a record. -/
abbrev proj (t : Tm) : Tm := .elim 0 0 .nil (.cons motive .nil) (.cons method .nil) .nil t

/-- a list with two members splits in two ways. -/
theorem split_two {α : Type} {before after : List α} {x y z : α}
    (h : [x, y] = before ++ z :: after) :
    (before = [] ∧ z = x) ∨ (before = [x] ∧ z = y) := by
  cases before with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons a rest =>
    cases rest with
    | nil => cases h; exact .inr ⟨rfl, rfl⟩
    | cons b more =>
      exfalso
      have := congrArg List.length h
      simp at this

/-- the record is direct, though one of its fields is omitted. -/
theorem direct : tagged.Direct := by
  refine ⟨rfl, ?_⟩
  intro M hM
  simp [tagged] at hM
  subst hM
  refine ⟨rfl, ?_⟩
  intro C hC
  simp at hC
  subst hC
  refine ⟨rfl, ?_⟩
  intro a ha
  simp at ha
  rcases ha with rfl | rfl <;> exact trivial

/-- the record needs no earlier declarations. -/
theorem checked (T : Signature) : tagged.Checked T := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => Examples.no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, tagged]
  · intro Δ t d
    cases d with
    | index m h => simp [tagged] at m; subst m; exact Examples.no_split h
    | ordinary m c h =>
        simp [tagged] at m; subst m; simp at c; subst c
        rcases split_two h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq <;> exact .litTy
    | domain m c h =>
        simp [tagged] at m; subst m; simp at c; subst c
        rcases split_two h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq
  · intro Δ N ix d
    cases d with
    | child m c h =>
        simp [tagged] at m; subst m; simp at c; subst c
        rcases split_two h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq
    | result m c =>
        simp [tagged] at m; subst m; simp at c; subst c
        exact .nil

/-- formation of the record type. -/
theorem ty (Γ : Ctx) : Judg S Γ (.typed D (.sort 0)) :=
  (checked _).form rfl rfl .nil .nil

/-- a record is typed. -/
theorem record (Γ : Ctx) (a b : Nat) : Judg S Γ (.typed (mk a b) D) :=
  .con (F := tagged) (C := ⟨[.ordinary false .litTy, .ordinary true .litTy], .nil⟩)
    rfl rfl rfl .nil (.cons .lit (.cons .lit .nil)) (ty Γ)

/-- the motive computes at every record. -/
theorem at_motive {Γ t} (h : Judg S Γ (.typed t D)) :
    Judg S Γ (.equal (.app true motive t) .litTy (.sort 0)) :=
  .beta (B := .sort 0) (ty _) .sort .litTy h

/-- the method before dependent conversion. -/
theorem method_type (Γ : Ctx) :
    Judg S Γ (.typed method (.pi false .litTy (.pi true .litTy .litTy))) :=
  .lam .litTy (.pi .litTy .litTy) (.lam .litTy .litTy (.var .here))

/-- the elimination at the dependent result type. -/
theorem elimination {Γ t} (h : Judg S Γ (.typed t D)) :
    Judg S Γ (.typed (proj t) (.app true motive t)) := by
  have meth : Judg S Γ (.typed method (.pi false .litTy (.pi true .litTy
      (.app true motive (.con 0 0 0 .nil (.cons (.var 1) (.cons (.var 0) .nil))))))) :=
    .conv (method_type Γ) (.piCong (.reflexive .litTy) (.piCong (.reflexive .litTy)
      (.symm (at_motive (.con (F := tagged)
        (C := ⟨[.ordinary false .litTy, .ordinary true .litTy], .nil⟩) rfl rfl rfl .nil
        (.cons (.var (.there .here)) (.cons (.var .here) .nil)) (ty _))))))
  exact .elim (F := tagged) (l := 0) (motive := motive) rfl rfl rfl .nil
    (.cons (.lam (ty _) .sort .litTy) .nil) (.cons meth .nil) .nil h

/-- the projection is a literal. -/
theorem result {Γ t} (h : Judg S Γ (.typed t D)) : Judg S Γ (.typed (proj t) .litTy) :=
  .conv (elimination h) (at_motive h)

/-- the closed definition: the number of a record. -/
abbrev body : Tm := proj (mk 3 5)

/-- the erased code of the definition: the recursor applied to the erased method and the
retained tuple of the record. -/
def code : Expr :=
  .app (.app (.glob (recName 0 0)) (.lam (.var 0))) (.con (tag 0 0 0) (.pair (.lit 5) .nil))

/-- the erasure drops the omitted tag. -/
theorem erased : erase S body = some code := rfl

/-- the definition is checked. -/
theorem definition : DefinitionChecked S .litTy body :=
  ⟨trivial, by simp [Tm.Scoped], ⟨0, .litTy⟩,
    result (record _ 3 5)⟩

/-- the definition is erasable. -/
theorem erasable : Erasable S body := by
  simp [Erasable, eraseWith, Layout.push]

/-- the program of the example. -/
def program : Program :=
  ⟨S.define 0 .litTy body, insertAt (fun _ => none) 0 code⟩

/-- the program is admitted by the declaration rules. -/
theorem pure_program : Pure program :=
  .define (P := ⟨S, fun _ => none⟩) (.family .empty rfl (checked _)) rfl definition erasable erased

/-- the only family is the record, which is direct. -/
theorem direct_program : ∀ f F, program.sig.families f = some F → F.Direct := by
  intro f F h
  simp [program, S, Signature.define, Signature.family, insertAt, Signature.empty] at h
  obtain ⟨rfl, rfl⟩ := h
  exact direct

/-- there is no table. -/
theorem no_tables : NoPrimitives program.sig := fun _ => rfl

/-- the runtime of the program. -/
def machine : Runtime := program.machine (fun _ _ => none)

/-- the runtime runs the program. -/
theorem runs : program.Runs machine := program.runs _ (fun _ _ h => by cases h)

/-- the erased code runs to the retained number, through the recursor and without the tag. -/
theorem execution : ∃ steps unfoldings, Eval machine .nil code steps unfoldings (.lit 5) := by
  have loaded : machine.globals (recName 0 0) = some (recBody 0 tagged 0 ⟨[], [⟨[.ordinary false .litTy,
      .ordinary true .litTy], .nil⟩]⟩) := (runs.recursors 0 0).trans rfl
  have glob : ∀ env, Eval machine env (.glob (recName 0 0)) _ _ _ := fun env =>
    .glob loaded .lam
  refine ⟨_, _, .app (.app (glob .nil) .lam .lam) (.con (.pair .lit .nil))
    (.caseCon (.var rfl) rfl (.app (.var rfl) (.var rfl) (.var rfl)))⟩

/-- **realisation for a record with an omitted field.** the run of the erased code is a realiser
of the kernel term, so the kernel term reduces to the literal which the run returns. -/
theorem projection : Reduces program.sig body (.lit 5) .litTy := by
  have ext : Extends S program.sig := Extends.define .litTy body rfl
  have ty : Typed program.sig body .litTy := (result (record _ 3 5)).extend ext
  have erasable : Erasable program.sig body := erasable
  have er : erase program.sig body = some code := erased
  obtain ⟨_, _, ev⟩ := execution
  have real := pure_program.direct_realisation direct_program no_tables.literal machine runs ty
    erasable er ev
  obtain ⟨n, eq, red⟩ := Real.literal real
  cases eq
  exact red

/-- the pure theorem for the example: kernel claims and adequacy at every observation type. -/
theorem sound : PureTheorem program machine :=
  pure_program.direct_pure direct_program no_tables.literal machine

end LambdaP.Full.DirectExamples
