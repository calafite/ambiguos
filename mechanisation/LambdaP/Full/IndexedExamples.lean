/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Staged
import LambdaP.Full.Examples
import LambdaP.Full.PlainExamples

/-!
# an indexed family inside the fundamental lemma

the length indexed lists, with a literal index, form a signature with no atomic table. the
fundamental lemma holds for it without a hypothesis on indices, so the kernel claims of the
canonicity theorem hold for a family which is not unindexed.
-/

namespace LambdaP.Full.IndexedExamples

open LambdaP.Full

/-- the length indexed lists over a type parameter: the index is a literal. -/
def vecFamily : Family :=
  ⟨[.sort 0], 0,
    [⟨[.litTy],
      [⟨[], .cons (.lit 0) .nil⟩,
       ⟨[.ordinary true .litTy, .ordinary true (.var 1),
         .recursive true [] 0 (.cons (.var 1) .nil)], .cons (.lit 1) .nil⟩]⟩]⟩

/-- the universe levels of the declared types. -/
def lvl : Ctx → Tm → Nat := fun Γ _ => if Γ = [] then 1 else 0

/-- the family is checked in every signature. -/
theorem vec_checked (S : Signature) : vecFamily.Checked S := by
  refine .intro (level := lvl) ?_ ?_ ?_ ?_ ?_
  · simp [Family.Targets, vecFamily]; intros; assumption
  · intro before t after h
    obtain ⟨rfl, rfl, rfl⟩ := Examples.split_one (by simpa [vecFamily] using h : [Tm.sort 0] = before ++ t :: after)
    exact .sort
  · intro Δ t d
    simp [lvl, vecFamily]
  · intro Δ t d
    cases d with
    | index m h =>
        simp [vecFamily] at m; subst m
        have : [Tm.litTy] = Δ ++ t :: _ := h
        obtain ⟨rfl, rfl, rfl⟩ := Examples.split_one this.symm.symm
        simp [lvl, vecFamily]
        exact .litTy
    | @ordinary M C before k t after m c h =>
        simp [vecFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · rcases before with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at h
          · obtain ⟨⟨rfl, rfl⟩, -⟩ := h
            simp [lvl, List.filterMap]
            exact .litTy
          · obtain ⟨rfl, ⟨rfl, rfl⟩, -⟩ := h
            simp [lvl, List.filterMap, Arg.ordinary?, vecFamily]
            exact .var (.there .here)
    | @domain M C before k tele member indices after earlier d later m c h split =>
        simp [vecFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · rcases before with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at h
          obtain ⟨rfl, rfl, ⟨hk, htele, hm, hix⟩, hafter⟩ := h
          subst htele
          rcases earlier with _ | _ <;> simp at split
  · intro Δ N ix d
    cases d with
    | @child M C before k tele j ix' after N' m c h found =>
        simp [vecFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · rcases before with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at h
          obtain ⟨rfl, rfl, ⟨hk, htele, hj, hix⟩, hafter⟩ := h
          subst htele hix
          subst hj
          simp [vecFamily] at found
          subst found
          simp [List.filterMap, Arg.ordinary?, vecFamily, Family.base, varSpine, Tm.spineSub, bound]
          exact .cons (.var (.there .here)) .nil
    | @result M C m c =>
        simp [vecFamily] at m; subst m; simp at c
        rcases c with rfl | rfl
        · simp [vecFamily]; exact .cons .lit .nil
        · simp [vecFamily, List.filterMap, Arg.ordinary?]; exact .cons .lit .nil


/-- the signature with the one family. -/
def vecSig : Signature := Signature.empty.family 0 vecFamily

/-- the signature is ordered. -/
theorem vec_ordered : Ordered vecSig := .family .empty rfl (vec_checked _)

/-- the type of lists of a given type and length. -/
abbrev vecOf (A n : Tm) : Tm := .data 0 0 (.cons A .nil) (.cons n .nil)

/-- the type of lists of literals of length zero is a type. -/
theorem vec_type : Judg vecSig [] (.typed (vecOf .litTy (.lit 0)) (.sort 0)) :=
  (vec_checked _).form (f := 0) (j := 0) rfl rfl (.cons .litTy .nil) (.cons .lit .nil)

/-- the empty list. -/
theorem vnil_typed : Judg vecSig [] (.typed (.con 0 0 0 (.cons .litTy .nil) .nil) (vecOf .litTy (.lit 0))) :=
  .con (F := vecFamily) (C := ⟨[], .cons (.lit 0) .nil⟩) rfl rfl rfl (.cons .litTy .nil) .nil vec_type


/-- a list of length one. -/
theorem vcons_typed : Judg vecSig [] (.typed
    (.con 0 0 1 (.cons .litTy .nil)
      (.cons (.lit 0) (.cons (.lit 5) (.cons (.con 0 0 0 (.cons .litTy .nil) .nil) .nil))))
    (vecOf .litTy (.lit 1))) :=
  .con (F := vecFamily) (C := ⟨[.ordinary true .litTy, .ordinary true (.var 1), .recursive true [] 0 (.cons (.var 1) .nil)], .cons (.lit 1) .nil⟩) rfl rfl rfl (.cons .litTy .nil)
    (.cons .lit (.cons .lit (.cons vnil_typed .nil)))
    ((vec_checked _).form (f := 0) (j := 0) rfl rfl (.cons .litTy .nil) (.cons .lit .nil))

/-- the signature has no atomic table. -/
theorem vec_noPrimitives : NoPrimitives vecSig := fun _ => rfl

/-- the family has an index, so the signature is outside the unindexed class. -/
theorem vec_indexed : ¬ Unindexed vecSig := by
  intro h
  have := h (f := 0) (F := vecFamily) rfl (vecFamily.members.head (by simp [vecFamily]))
    (List.head_mem _)
  simp [vecFamily] at this

/-- the kernel claims for the indexed signature, with no hypothesis on indices. -/
theorem vec_kernel (R : Runtime) : PureKernel vecSig :=
  vec_ordered.noPrimitivesKernel vec_noPrimitives R

/-- no closed term of the empty type, in a signature with an indexed family. -/
theorem vec_consistent (R : Runtime) {b : Tm} : ¬ Typed vecSig b .void := (vec_kernel R).consistent

/-- the booleans, a table on them, and then the indexed lists: a table over data in a signature
with an indexed family, declared after the table. -/
def tableThenVec : Signature := PlainExamples.extended.family 1 vecFamily

/-- the declarations are in the early order. -/
theorem tableThenVec_early : Early tableThenVec true :=
  (.indexed (.operation (.family .empty rfl (PlainExamples.bool_checked _)
    (by simp [PlainExamples.boolFamily])) rfl PlainExamples.toLit_checked) rfl (vec_checked _))

/-- the kernel claims hold for a signature with a table over data and an indexed family. -/
theorem tableThenVec_kernel (R : Runtime) : PureKernel tableThenVec :=
  tableThenVec_early.kernel R

/-- the signature is not unindexed, so the unindexed theorem does not apply to it. -/
theorem tableThenVec_indexed : ¬ Unindexed tableThenVec := by
  intro h
  have := h (f := 1) (F := vecFamily) (by simp [tableThenVec, Signature.family, insertAt])
    (vecFamily.members.head (by simp [vecFamily])) (List.head_mem _)
  simp [vecFamily] at this

/-- the table reads data, so the literal theorem does not apply either. -/
theorem tableThenVec_data : ¬ LiteralTables tableThenVec := by
  intro h
  have := h (o := 0) (p := PlainExamples.toLit) (by
    simp [tableThenVec, Signature.family, PlainExamples.extended, Signature.operation, insertAt])
    PlainExamples.boolType (by simp [PlainExamples.toLit])
  simp [PlainExamples.boolType] at this

end LambdaP.Full.IndexedExamples
