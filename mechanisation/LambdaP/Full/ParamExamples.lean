/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.ShallowPure
import LambdaP.Full.Examples
import LambdaP.Run

/-!
# a parameterised list, folded by a recursor

the family `listFam` is the list of elements of a type parameter. the cons field has a type which
depends on the parameter, and its tail is a recursive field. the realisation theorem for shallow
families turns the run of the erased recursor into a conversion of the kernel term.
-/

namespace LambdaP.Full.ParamExamples

/-- lists over a type parameter. -/
def listFam : Family :=
  ⟨[.sort 0], 0, [⟨[], [⟨[], .nil⟩,
    ⟨[.ordinary true (.var 0), .recursive true [] 0 .nil], .nil⟩]⟩]⟩

/-- the lists of the first argument. -/
abbrev listOf (A : Tm) : Tm := .data 0 0 (.cons A .nil) .nil

/-- the signature with lists. -/
def S : Signature := Signature.empty.family 0 listFam

/-- the universe levels of the declared types. -/
def lvl : Ctx → Tm → Nat := fun Γ _ => if Γ = [] then 1 else 0

/-- the family is shallow. -/
theorem shallow : listFam.Shallow := by
  intro M hM
  simp [listFam] at hM
  subst hM
  refine ⟨rfl, ?_⟩
  intro C hC
  simp at hC
  rcases hC with rfl | rfl
  · exact ⟨rfl, by simp⟩
  · refine ⟨rfl, ?_⟩
    intro a ha
    simp at ha
    rcases ha with rfl | rfl
    · exact trivial
    · exact ⟨rfl, rfl⟩

/-- the family is checked in every signature. -/
theorem checked (T : Signature) : listFam.Checked T := by
  refine .intro (level := lvl) ?_ ?_ ?_ ?_ ?_
  · simp [Family.Targets, listFam]; intros; assumption
  · intro before t after h
    obtain ⟨rfl, rfl, rfl⟩ := Examples.split_one
      (by simpa [listFam] using h : [Tm.sort 0] = before ++ t :: after)
    exact .sort
  · intro Δ t d
    simp [lvl, listFam]
  · intro Δ t d
    cases d with
    | index m h => simp [listFam] at m; subst m; exact Examples.no_split h
    | @ordinary M C before k t after m c h =>
        simp [listFam] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · rcases before with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at h
          · obtain ⟨⟨rfl, rfl⟩, -⟩ := h
            simp [lvl, listFam, List.filterMap]
            exact .var .here
    | @domain M C before k tele member indices after earlier d later m c h split =>
        simp [listFam] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · rcases before with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at h
          obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
          rcases earlier with _ | _ <;> simp at split
  · intro Δ N ix d
    cases d with
    | @child M C before k tele j ix' after N' m c h found =>
        simp [listFam] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · rcases before with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at h
          obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
          simp [listFam] at found
          subst found
          simp [List.filterMap, Arg.ordinary?, listFam, Family.base, varSpine, Tm.spineSub, bound]
          exact .nil
    | @result M C m c =>
        simp [listFam] at m; subst m; simp at c
        rcases c with rfl | rfl
        · simp [listFam, Family.base, bound]; exact .nil
        · simp [listFam, Family.base, bound]; exact .nil

/-- the type of lists of literals. -/
abbrev L : Tm := listOf .litTy

/-- the empty list of literals. -/
abbrev nilL : Tm := .con 0 0 0 (.cons .litTy .nil) .nil

/-- a list of literals with the given head and tail. -/
abbrev consL (x t : Tm) : Tm := .con 0 0 1 (.cons .litTy .nil) (.cons x (.cons t .nil))

/-- the list of literals is a type. -/
theorem ty (Γ : Ctx) : Judg S Γ (.typed L (.sort 0)) :=
  (checked _).form (f := 0) (j := 0) rfl rfl (.cons .litTy .nil) .nil

/-- the empty list is typed. -/
theorem nil_typed (Γ : Ctx) : Judg S Γ (.typed nilL L) :=
  .con (F := listFam) (C := ⟨[], .nil⟩) rfl rfl rfl (.cons .litTy .nil) .nil (ty Γ)

/-- a cons cell is typed. -/
theorem cons_typed {Γ x t} (hx : Judg S Γ (.typed x .litTy)) (ht : Judg S Γ (.typed t L)) :
    Judg S Γ (.typed (consL x t) L) :=
  .con (F := listFam) (C := ⟨[.ordinary true (.var 0), .recursive true [] 0 .nil], .nil⟩)
    rfl rfl rfl (.cons .litTy .nil) (.cons hx (.cons ht .nil)) (ty Γ)

/-- the motive is constant. -/
abbrev motive : Tm := .lam true L .litTy

/-- the motive computes at every list. -/
theorem at_motive {Γ t} (h : Judg S Γ (.typed t L)) :
    Judg S Γ (.equal (.app true motive t) .litTy (.sort 0)) :=
  .beta (B := .sort 0) (ty _) .sort .litTy h

/-- the method for the empty list. -/
abbrev nilMethod : Tm := .lit 0

/-- the method for a cons cell returns its head. -/
abbrev consMethod : Tm := .lam true .litTy (.lam true L (.lam true (.app true motive (.var 0)) (.var 2)))

/-- the fold of a list: zero on the empty list, the head on a cons cell. -/
abbrev proj (t : Tm) : Tm :=
  .elim 0 0 (.cons .litTy .nil) (.cons motive .nil) (.cons nilMethod (.cons consMethod .nil)) .nil t

/-- the nil method has the type of the motive at the empty list. -/
theorem nil_method (Γ : Ctx) : Judg S Γ (.typed nilMethod (.app true motive nilL)) :=
  .conv .lit (.symm (at_motive (nil_typed Γ)))

/-- the type of the induction hypothesis of the cons method is a type. -/
theorem hyp_type (Γ : Ctx) : Judg S (L :: Γ) (.typed (.app true motive (.var 0)) (.sort 0)) :=
  .app (A := L) (B := .sort 0) (.lam (ty _) .sort .litTy) (.var .here)

/-- the cons method before conversion. -/
theorem cons_method_raw (Γ : Ctx) : Judg S Γ (.typed consMethod
    (.pi true .litTy (.pi true L (.pi true (.app true motive (.var 0)) .litTy)))) :=
  .lam .litTy (.pi (ty _) (.pi (hyp_type _) .litTy))
    (.lam (ty _) (.pi (hyp_type _) .litTy)
      (.lam (hyp_type _) .litTy (.var (.there (.there .here)))))

/-- the cons method at the type required by the eliminator. -/
theorem cons_method (Γ : Ctx) : Judg S Γ (.typed consMethod
    (.pi true .litTy (.pi true L (.pi true (.app true motive (.var 0))
      (.app true motive (consL (.var 2) (.var 1))))))) :=
  .conv (cons_method_raw Γ) (.piCong (.reflexive .litTy) (.piCong (.reflexive (ty _))
    (.piCong (.reflexive (hyp_type _)) (.symm (at_motive
      (cons_typed (.var (.there (.there .here))) (.var (.there .here))))))))

/-- the elimination at the dependent result type. -/
theorem elimination {Γ t} (h : Judg S Γ (.typed t L)) :
    Judg S Γ (.typed (proj t) (.app true motive t)) :=
  .elim (F := listFam) (l := 0) (motive := motive) rfl rfl rfl (.cons .litTy .nil)
    (.cons (.lam (ty _) .sort .litTy) .nil)
    (.cons (nil_method Γ) (.cons (cons_method Γ) .nil)) .nil h

/-- the fold is a literal. -/
theorem result {Γ t} (h : Judg S Γ (.typed t L)) : Judg S Γ (.typed (proj t) .litTy) :=
  .conv (elimination h) (at_motive h)

/-- the closed definition: the head of a list of one element. -/
abbrev body : Tm := proj (consL (.lit 7) nilL)

/-- the erased code: the recursor applied to the erased methods and the retained tuple of the
list. the type parameter and its argument leave no trace. -/
def code : Expr :=
  .app (.app (.app (.glob (recName 0 0)) (.lit 0)) (.lam (.lam (.lam (.var 2)))))
    (.con 2 (.pair (.lit 7) (.pair (.con 0 .nil) .nil)))

/-- the erasure of the definition. -/
theorem erased : erase S body = some code := rfl

/-- the definition is checked. -/
theorem definition : DefinitionChecked S .litTy body :=
  ⟨trivial, by simp [Tm.Scoped], ⟨0, .litTy⟩, result (cons_typed .lit (nil_typed _))⟩

/-- the definition is erasable. -/
theorem erasable : Erasable S body := by
  simp [Erasable, eraseWith, Layout.push]

/-- the program of the example. -/
def program : Program :=
  ⟨S.define 0 .litTy body, insertAt (fun _ => none) 0 code⟩

/-- the program is admitted by the declaration rules. -/
theorem pure_program : Pure program :=
  .define (P := ⟨S, fun _ => none⟩) (.family .empty rfl (checked _)) rfl definition erasable erased

/-- the only family is the list, which is shallow. -/
theorem shallow_program : ∀ f F, program.sig.families f = some F → F.Shallow := by
  intro f F h
  simp [program, S, Signature.define, Signature.family, insertAt, Signature.empty] at h
  obtain ⟨rfl, rfl⟩ := h
  exact shallow

/-- the list has a parameter, so the family is not direct. -/
theorem not_direct : ¬ listFam.Direct := fun h => by simp [listFam, Family.Direct] at h

/-- there is no table. -/
theorem no_tables : NoPrimitives program.sig := fun _ => rfl

/-- the runtime of the program. -/
def machine : Runtime := program.machine (fun _ _ => none)

/-- the runtime runs the program. -/
theorem runs : program.Runs machine := program.runs _ (fun _ _ h => by cases h)

/-- the erased code runs to the head of the list. -/
theorem execution : ∃ steps unfoldings, Eval machine .nil code steps unfoldings (.lit 7) := by
  obtain ⟨s, u, ran⟩ : ∃ s u, LambdaP.eval machine 40 .nil code = some (.lit 7, s, u) := ⟨_, _, rfl⟩
  exact ⟨s, u, LambdaP.eval_sound _ _ _ _ _ _ _ ran⟩

/-- **realisation for a parameterised list.** the run of the erased recursor is a realiser of the
kernel term, so the kernel term reduces to the literal which the run returns. the closed theorem
used is the one for shallow families. -/
theorem fold : Reduces program.sig body (.lit 7) .litTy := by
  have ext : Extends S program.sig := Extends.define .litTy body rfl
  have ty : Typed program.sig body .litTy :=
    (result (cons_typed .lit (nil_typed _))).extend ext
  have erasable : Erasable program.sig body := erasable
  have er : erase program.sig body = some code := erased
  obtain ⟨_, _, ev⟩ := execution
  have real := pure_program.shallow_realisation shallow_program no_tables.literal machine runs ty
    erasable er ev
  obtain ⟨n, eq, red⟩ := Real.literal real
  cases eq
  exact red

/-- the pure theorem for the example: kernel claims and adequacy at every observation type. -/
theorem sound : PureTheorem program machine :=
  pure_program.shallow_pure shallow_program no_tables.literal machine

end LambdaP.Full.ParamExamples
