/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.Structural
import LambdaP.Full.Examples

/-!
# computation in a checked recursive block
-/

namespace LambdaP.Full.Computation

/-- naturals with a direct recursive field. -/
def naturals : Family :=
  ⟨[], 0, [⟨[], [⟨[], .nil⟩, ⟨[.recursive true [] 0 .nil], .nil⟩]⟩]⟩

/-- the signature of the example. -/
def S : Signature := Signature.empty.family 0 naturals

/-- the type of naturals. -/
abbrev D : Tm := .data 0 0 .nil .nil

/-- zero. -/
abbrev z : Tm := .con 0 0 0 .nil .nil

/-- successor. -/
abbrev successor (t : Tm) : Tm := .con 0 0 1 .nil (.cons t .nil)

/-- the constant literal motive. -/
abbrev motive : Tm := .lam true D .litTy

/-- the step method returns the induction hypothesis. -/
abbrev step : Tm := .lam true D (.lam true .litTy (.var 0))

/-- the block returns seven at zero and recurses at successor. -/
def block : Block :=
  ⟨0, 0, [], .nil, .cons motive .nil, .cons (.lit 7) (.cons step .nil)⟩

/-- elimination at the major premise. -/
abbrev test (t : Tm) : Tm := .elim 0 0 .nil block.motives block.methods .nil t

/-- the family is checked without any earlier declarations. -/
theorem checked (T : Signature) : naturals.Checked T := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => Examples.no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, naturals]; intros; assumption
  · intro Δ t d
    cases d with
    | index m h => simp [naturals] at m; subst m; exact Examples.no_split h
    | ordinary m c h =>
        simp [naturals] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · obtain ⟨_, eq, _⟩ := Examples.split_one h; cases eq
    | domain m c h split =>
        simp [naturals] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · obtain ⟨_, eq, _⟩ := Examples.split_one h
          cases eq
          exact Examples.no_split split
  · intro Δ N ix d
    cases d with
    | child m c h found =>
        simp [naturals] at m; subst m; simp at c
        rcases c with rfl | rfl
        · exact Examples.no_split h
        · obtain ⟨_, eq, _⟩ := Examples.split_one h
          cases eq; cases found; exact .nil
    | result m c =>
        simp [naturals] at m; subst m; simp at c
        rcases c with rfl | rfl <;> exact .nil

/-- formation of the example type. -/
theorem ty (Γ : Ctx) : Judg S Γ (.typed D (.sort 0)) :=
  (checked _).form rfl rfl .nil .nil

/-- zero is a natural. -/
theorem zero (Γ : Ctx) : Judg S Γ (.typed z D) :=
  .con (F := naturals) (C := ⟨[], .nil⟩) rfl rfl rfl .nil .nil (ty Γ)

/-- successor preserves typing. -/
theorem succ {Γ t} (h : Judg S Γ (.typed t D)) :
    Judg S Γ (.typed (successor t) D) :=
  .con (F := naturals) (C := ⟨[.recursive true [] 0 .nil], .nil⟩)
    rfl rfl rfl .nil (.cons h .nil) (ty Γ)

/-- the motive computes at every natural. -/
theorem at_motive {Γ t} (h : Judg S Γ (.typed t D)) :
    Judg S Γ (.equal (.app true motive t) .litTy (.sort 0)) :=
  .beta (B := .sort 0) (ty _) .sort .litTy h

/-- typing of the step before dependent conversion. -/
theorem step_type (Γ : Ctx) :
    Judg S Γ (.typed step (.pi true D (.pi true .litTy .litTy))) :=
  .lam (ty _) (.pi .litTy .litTy) (.lam .litTy .litTy (.var .here))

/-- elimination at the dependent result type. -/
theorem elimination {Γ t} (h : Judg S Γ (.typed t D)) :
    Judg S Γ (.typed (test t) (.app true motive t)) := by
  have steph : Judg S Γ (.typed step (.pi true D
      (.pi true (.app true motive (.var 0)) (.app true motive (successor (.var 1)))))) :=
    .conv (step_type Γ) (.piCong (.reflexive (ty _)) (.piCong
      (.symm (at_motive (.var .here)))
      (.symm (at_motive (succ (.var (.there .here)))))))
  exact .elim (F := naturals) (l := 0) (motive := motive) rfl rfl rfl .nil
    (.cons (.lam (ty _) .sort .litTy) .nil)
    (.cons (.conv .lit (.symm (at_motive (zero _)))) (.cons steph .nil)) .nil h

/-- the same elimination after conversion. -/
theorem result {Γ t} (h : Judg S Γ (.typed t D)) :
    Judg S Γ (.typed (test t) .litTy) :=
  .conv (elimination h) (at_motive h)

/-- a typed computation passes both the field and the recursive result. -/
theorem iota : Judg S [] (.equal (test (successor z))
    (.app true (.app true step z) (test z)) .litTy) := by
  have applied : Judg S [] (.typed (.app true step z) (.pi true .litTy .litTy)) :=
    .app (step_type _) (zero _)
  exact .iota (F := naturals) (C := ⟨[.recursive true [] 0 .nil], .nil⟩)
    (method := step) rfl rfl rfl rfl trivial trivial (result (succ (zero _)))
    (.app (B := .litTy) applied (result (zero _)))

/-- the block is justified by the same elimination. -/
theorem block_checked : block.Checked S naturals (fun _ => .pi true D .litTy) := by
  refine ⟨rfl, ?_⟩
  intro j M h
  cases j with
  | succ j => cases j <;> cases h
  | zero =>
      cases h
      refine ⟨rfl, ⟨?_, ?_, ⟨0, .pi (ty _) .litTy⟩,
        .lam (ty _) .litTy (result (.var .here))⟩, ?_, rfl⟩
      · simp [Tm.Scoped]
      · change Tm.Scoped 0 (.lam true D (test (.var 0)))
        simp [block, step, motive, D, Tm.Scoped]
      · change Erasable S (.lam true D (test (.var 0)))
        simp [test, block, step, motive, D, Erasable]

/-- the checked program. -/
def program : Program :=
  (Program.mk S (fun _ => none)).block block naturals (fun _ => .pi true D .litTy)

/-- the recursive program is admitted by the declaration rules. -/
theorem pure_program : Pure program :=
  .block (.family .empty rfl (checked _)) block_checked

/-- runtime code for the structural definition. -/
def body : Expr :=
  .lam (.case (.var 0) (.alt 0 (.lit 7) (.alt 2 (.app (.glob (totalName 0)) (.var 0)) .noalt)))

/-- the derived code calls the block on its direct child. -/
theorem compiled : program.bodies 0 = some body := rfl

/-- no primitives are used by the program. -/
def machine := program.machine (fun _ _ => none)

/-- this is the runtime of the checked program. -/
theorem runs : program.Runs machine :=
  program.runs _ (fun _ _ h => by cases h)

/-- a recursive call at one takes two global lookups, two applications
and two case selections. -/
theorem execution : Eval machine .nil
    (.app (.glob (totalName 0)) (.con 2 (.pair (.con 0 .nil) .nil))) 6 0 (.lit 7) := by
  have load : ∀ env, Eval machine env (.glob (totalName 0)) 1 0
      (.clos .nil (.case (.var 0) (.alt 0 (.lit 7)
        (.alt 2 (.app (.glob (totalName 0)) (.var 0)) .noalt)))) :=
    fun _ => .glob (body := body) (s := 0) (u := 0) compiled .lam
  refine .app (load _) (.con (.pair (.con .nil) .nil)) (s₃ := 4) (u₃ := 0) ?_
  refine .caseCon (tag := 2) (fields := .pair (.con 0 .nil) .nil)
    (branch := .app (.glob (totalName 0)) (.var 0)) (s₁ := 0) (u₁ := 0) (s₂ := 3) (u₂ := 0)
    (.var rfl) rfl ?_
  refine .app (load _) (w := .con 0 .nil) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 0)
    (.var rfl) ?_
  exact .caseCon (tag := 0) (fields := .nil) (branch := .lit 7) (s₁ := 0) (u₁ := 0)
    (s₂ := 0) (u₂ := 0) (.var rfl) rfl .lit

end LambdaP.Full.Computation
