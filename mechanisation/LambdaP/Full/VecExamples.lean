/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.FlatPure
import LambdaP.Full.IndexedExamples
import LambdaP.Run

/-!
# a length indexed vector, folded by a recursor

the family `vecFamily` of the indexed examples has a type parameter, a literal index and a tail
whose index is an earlier field. the fold below takes the head of a vector of length one. its
motive depends on the index, the realisation theorem for flat families turns the run of the erased
recursor into a conversion of the kernel term, and the result holds for a family with indices.
-/

namespace LambdaP.Full.VecExamples

open LambdaP.Full.IndexedExamples

/-- the vectors of literals of a given length. -/
abbrev V (n : Tm) : Tm := vecOf .litTy n

/-- the empty vector of literals. -/
abbrev vnil : Tm := .con 0 0 0 (.cons .litTy .nil) .nil

/-- a vector of literals with its length, head and tail. -/
abbrev vcons (n x t : Tm) : Tm := .con 0 0 1 (.cons .litTy .nil) (.cons n (.cons x (.cons t .nil)))

/-- the vectors of a typed length are types. -/
theorem vec_form {Γ n} (hn : Judg vecSig Γ (.typed n .litTy)) :
    Judg vecSig Γ (.typed (V n) (.sort 0)) :=
  (vec_checked _).form (f := 0) (j := 0) rfl rfl (.cons .litTy .nil) (.cons hn .nil)

/-- the empty vector is typed. -/
theorem vnil_ty (Γ : Ctx) : Judg vecSig Γ (.typed vnil (V (.lit 0))) :=
  .con (F := vecFamily) (C := ⟨[], .cons (.lit 0) .nil⟩) rfl rfl rfl (.cons .litTy .nil) .nil
    (vec_form .lit)

/-- a cons cell is typed at length one. -/
theorem vcons_ty {Γ n x t} (hn : Judg vecSig Γ (.typed n .litTy))
    (hx : Judg vecSig Γ (.typed x .litTy)) (ht : Judg vecSig Γ (.typed t (V n))) :
    Judg vecSig Γ (.typed (vcons n x t) (V (.lit 1))) :=
  .con (F := vecFamily) (C := ⟨[.ordinary true .litTy, .ordinary true (.var 1),
      .recursive true [] 0 (.cons (.var 1) .nil)], .cons (.lit 1) .nil⟩) rfl rfl rfl
    (.cons .litTy .nil) (.cons hn (.cons hx (.cons ht .nil))) (vec_form .lit)

/-- the motive is constant but depends on the length and the vector. -/
abbrev motive : Tm := .lam true .litTy (.lam true (V (.var 0)) .litTy)

/-- the motive is a function of the length and the vector. -/
theorem motive_ty (Γ : Ctx) : Judg vecSig Γ (.typed motive
    (.pi true .litTy (.pi true (V (.var 0)) (.sort 0)))) :=
  .lam .litTy (.pi (vec_form (.var .here)) .sort)
    (.lam (vec_form (.var .here)) .sort .litTy)

/-- the motive computes at every length and vector. -/
theorem at_motive {Γ n t} (hn : Judg vecSig Γ (.typed n .litTy))
    (ht : Judg vecSig Γ (.typed t (V n))) :
    Judg vecSig Γ (.equal (.app true (.app true motive n) t) .litTy (.sort 0)) := by
  have first : Judg vecSig Γ (.equal (.app true motive n) (.lam true (V n) .litTy)
      (.pi true (V n) (.sort 0))) :=
    .beta (B := .pi true (V (.var 0)) (.sort 0)) .litTy (.pi (vec_form (.var .here)) .sort)
      (.lam (vec_form (.var .here)) .sort .litTy) hn
  have second := Judg.appCong (k := true) (B := .sort 0) first (.reflexive ht)
  exact .trans second (.beta (B := .sort 0) (vec_form hn) .sort .litTy ht)

/-- the method for the empty vector. -/
abbrev nilMethod : Tm := .lit 0

/-- the method for a cons cell returns its head. -/
abbrev consMethod : Tm :=
  .lam true .litTy (.lam true .litTy (.lam true (V (.var 1))
    (.lam true (.app true (.app true motive (.var 2)) (.var 0)) (.var 2))))

/-- the fold of a vector: zero on the empty vector, the head on a cons cell. -/
abbrev proj (t : Tm) : Tm :=
  .elim 0 0 (.cons .litTy .nil) (.cons motive .nil) (.cons nilMethod (.cons consMethod .nil))
    (.cons (.lit 1) .nil) t

/-- the nil method has the type of the motive at the empty vector. -/
theorem nil_method (Γ : Ctx) :
    Judg vecSig Γ (.typed nilMethod (.app true (.app true motive (.lit 0)) vnil)) :=
  .conv .lit (.symm (at_motive .lit (vnil_ty Γ)))

/-- the type of the induction hypothesis of the cons method is a type. -/
theorem hyp_type (Γ : Ctx) : Judg vecSig (V (.var 1) :: .litTy :: .litTy :: Γ)
    (.typed (.app true (.app true motive (.var 2)) (.var 0)) (.sort 0)) :=
  .app (A := V (.var 2)) (B := .sort 0)
    (.app (A := .litTy) (B := .pi true (V (.var 0)) (.sort 0)) (motive_ty _)
      (.var (.there (.there .here))))
    (.var .here)

/-- the cons method before conversion. -/
theorem cons_method_raw (Γ : Ctx) : Judg vecSig Γ (.typed consMethod
    (.pi true .litTy (.pi true .litTy (.pi true (V (.var 1))
      (.pi true (.app true (.app true motive (.var 2)) (.var 0)) .litTy))))) :=
  .lam .litTy (.pi .litTy (.pi (vec_form (.var (.there .here))) (.pi (hyp_type _) .litTy)))
    (.lam .litTy (.pi (vec_form (.var (.there .here))) (.pi (hyp_type _) .litTy))
      (.lam (vec_form (.var (.there .here))) (.pi (hyp_type _) .litTy)
        (.lam (hyp_type _) .litTy (.var (.there (.there .here))))))

/-- the cons method at the type required by the eliminator. -/
theorem cons_method (Γ : Ctx) : Judg vecSig Γ (.typed consMethod
    (.pi true .litTy (.pi true .litTy (.pi true (V (.var 1))
      (.pi true (.app true (.app true motive (.var 2)) (.var 0))
        (.app true (.app true motive (.lit 1)) (vcons (.var 3) (.var 2) (.var 1)))))))) :=
  .conv (cons_method_raw Γ) (.piCong (.reflexive .litTy) (.piCong (.reflexive .litTy)
    (.piCong (.reflexive (vec_form (.var (.there .here)))) (.piCong (.reflexive (hyp_type _))
      (.symm (at_motive .lit (vcons_ty (.var (.there (.there (.there .here))))
        (.var (.there (.there .here))) (.var (.there .here)))))))))

/-- the elimination at the dependent result type. -/
theorem elimination {Γ t} (h : Judg vecSig Γ (.typed t (V (.lit 1)))) :
    Judg vecSig Γ (.typed (proj t) (.app true (.app true motive (.lit 1)) t)) :=
  .elim (F := vecFamily) (l := 0) (motive := motive) rfl rfl rfl (.cons .litTy .nil)
    (.cons (motive_ty _) .nil) (.cons (nil_method Γ) (.cons (cons_method Γ) .nil))
    (.cons .lit .nil) h

/-- the fold is a literal. -/
theorem result {Γ t} (h : Judg vecSig Γ (.typed t (V (.lit 1)))) :
    Judg vecSig Γ (.typed (proj t) .litTy) :=
  .conv (elimination h) (at_motive .lit h)

/-- the closed definition: the head of a vector of length one. -/
abbrev body : Tm := proj (vcons (.lit 0) (.lit 7) vnil)

/-- the erased code: the recursor applied to the erased methods and the retained tuple of the
vector. the type parameter leaves no trace and the length is a retained literal field. -/
def code : Expr :=
  .app (.app (.app (.glob (recName 0 0)) (.lit 0)) (.lam (.lam (.lam (.lam (.var 2))))))
    (.con 2 (.pair (.lit 0) (.pair (.lit 7) (.pair (.con 0 .nil) .nil))))

/-- the erasure of the definition. -/
theorem erased : erase vecSig body = some code := rfl

/-- the definition is checked. -/
theorem definition : DefinitionChecked vecSig .litTy body :=
  ⟨trivial, by simp [Tm.Scoped], ⟨0, .litTy⟩, result (vcons_ty .lit .lit (vnil_ty _))⟩

/-- the definition is erasable. -/
theorem erasable : Erasable vecSig body := by
  simp [Erasable, eraseWith, Layout.push]

/-- the program of the example. -/
def program : Program :=
  ⟨vecSig.define 0 .litTy body, insertAt (fun _ => none) 0 code⟩

/-- the program is admitted by the declaration rules. -/
theorem pure_program : Pure program :=
  .define (P := ⟨vecSig, fun _ => none⟩) (.family .empty rfl (vec_checked _)) rfl definition
    erasable erased

/-- the vector family is flat, though it has an index and a recursive field with an index. -/
theorem flat : vecFamily.Flat := by
  intro M hM C hC a ha
  simp [vecFamily] at hM
  subst hM
  simp at hC
  rcases hC with rfl | rfl
  · simp at ha
  · simp at ha
    rcases ha with rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · rfl

/-- the only family is the vectors, which are flat. -/
theorem flat_program : ∀ f F, program.sig.families f = some F → F.Flat := by
  intro f F h
  simp [program, vecSig, Signature.define, Signature.family, insertAt, Signature.empty] at h
  obtain ⟨rfl, rfl⟩ := h
  exact flat

/-- the vectors have an index, so they are not shallow and the theorem of the previous step does
not apply. -/
theorem not_shallow : ¬ vecFamily.Shallow := by
  intro h
  have := (h ⟨[.litTy], [⟨[], .cons (.lit 0) .nil⟩,
    ⟨[.ordinary true .litTy, .ordinary true (.var 1),
      .recursive true [] 0 (.cons (.var 1) .nil)], .cons (.lit 1) .nil⟩]⟩
    (by simp [vecFamily])).1
  simp at this

/-- there is no table. -/
theorem no_tables : NoPrimitives program.sig := fun _ => rfl

/-- the runtime of the program. -/
def machine : Runtime := program.machine (fun _ _ => none)

/-- the runtime runs the program. -/
theorem runs : program.Runs machine := program.runs _ (fun _ _ h => by cases h)

/-- the erased code runs to the head of the vector. -/
theorem execution : ∃ steps unfoldings, Eval machine .nil code steps unfoldings (.lit 7) := by
  obtain ⟨s, u, ran⟩ : ∃ s u, LambdaP.eval machine 40 .nil code = some (.lit 7, s, u) :=
    ⟨_, _, rfl⟩
  exact ⟨s, u, LambdaP.eval_sound _ _ _ _ _ _ _ ran⟩

/-- **realisation for a length indexed vector.** the run of the erased recursor is a realiser of
the kernel term, so the kernel term reduces to the literal which the run returns. the closed
theorem used is the one for flat families. -/
theorem fold : Reduces program.sig body (.lit 7) .litTy := by
  have ext : Extends vecSig program.sig := Extends.define .litTy body rfl
  have ty : Typed program.sig body .litTy :=
    (result (vcons_ty .lit .lit (vnil_ty _))).extend ext
  have erasable : Erasable program.sig body := erasable
  have er : erase program.sig body = some code := erased
  obtain ⟨_, _, ev⟩ := execution
  have real := pure_program.flat_realisation flat_program no_tables.literal machine runs ty
    erasable er ev
  obtain ⟨n, eq, red⟩ := Real.literal real
  cases eq
  exact red

/-- the pure theorem for the example: kernel claims and adequacy at every observation type. -/
theorem sound : PureTheorem program machine :=
  pure_program.flat_pure flat_program no_tables.literal machine

end LambdaP.Full.VecExamples
