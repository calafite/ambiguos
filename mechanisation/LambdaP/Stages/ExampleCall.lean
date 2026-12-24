/-
author: Walter Linhares
created: 2026-12-24
modified: 2026-12-24
-/

import LambdaP.Run
import LambdaP.Stages.Calls
import LambdaP.Stages.Equivalence

/-!
# a higher-order primitive with a callback which unfolds a partial constant

the base has the booleans and one higher-order primitive, which applies a function twice to a
boolean. it also takes a proof, which is omitted at runtime. the partial constant has the witness
`False` everywhere and the body `True` everywhere, so the depth of the interpretation is visible.
the run of the call with a callback to the constant returns `True` in seven steps and unfolds the
constant twice, once in each callback. the same call written as an application of the definition
returns the same value with the same unfoldings in nine steps: one more for each retained argument.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.ExampleCall

open LambdaP.Full.PlainExamples

/-- the type of a function on the booleans. -/
abbrev testType : Tm := .pi true boolType boolType

/-- **the primitive**: a function, a boolean and an omitted proof about the boolean. it applies the
function twice. -/
def twice : Abbreviation where
  arguments := [(true, testType), (true, boolType), (false, .id boolType (.var 0) (.var 0))]
  result := boolType
  term := .app true (.var 2) (.app true (.var 2) (.var 1))

/-- the runtime body of the primitive: the function is the variable one, the boolean the variable
zero, and the proof has no variable. -/
def twiceCode : Expr := .app (.var 1) (.app (.var 1) (.var 0))

/-- the base: the booleans and the primitive. -/
def base : Base :=
  ⟨⟨signature.abbreviate 0 twice, insertAt (fun _ => none) 0 (abstractions 2 twiceCode)⟩,
    fun _ _ => none⟩

/-- a function on the booleans has a type. -/
theorem test_form {S : Signature} (h : S.families 0 = some boolFamily) (Γ : Ctx) :
    Judg S Γ (.typed testType (.sort 0)) :=
  .pi (i := 0) (j := 0) (boolRules h _).1 (boolRules h _).1

/-- the primitive passes the checks of the paper. -/
theorem twice_checked : twice.Checked signature := by
  have bool := fun Γ => (boolRules (S := signature) rfl Γ).1
  refine ⟨.cons ⟨0, test_form rfl _⟩ (.cons ⟨0, bool _⟩ (.cons ⟨0, ?_⟩ .nil)), ⟨0, bool _⟩, ?_⟩
  · exact .id (bool _) (.var .here) (.var .here)
  · have function : Judg signature (bindCtx twice.arguments []) (.typed (.var 2) testType) :=
      .var (.there (.there .here))
    exact .app (B := boolType) function (.app (B := boolType) function (.var (.there .here)))

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := twice_checked.pure (P := ⟨signature, fun _ => none⟩) (e := twiceCode)
    (.family .empty rfl (bool_checked _)) rfl
    (by simp [twice, Abbreviation.whole, lams, Erasable]; rfl) rfl
  booleans := rfl
  tables := fun _ _ _ h => by cases h

/-- the runtime body of the primitive is the erasure of its term. -/
theorem body_is_code : (machine base []).higher 0 = twiceCode := rfl

/-- the base offers the primitive. -/
theorem offered : base.program.sig.Offers 0 twice :=
  twice_checked.offers ordered rfl

/-- the partial constant, with the witness `False` and the body `True`. -/
def yesBlock : Stage := .partials [⟨1, testType, .lam true boolType falsity,
  .lam true boolType truth⟩]

/-- the callback, which calls the partial constant. -/
abbrev callback : Tm := .lam true boolType (.app true (.const 1) (.var 0))

/-- the arguments of the call: the callback, `False`, and a proof about `False`. -/
abbrev arguments : Tm := .cons callback (.cons falsity (.cons (.refl boolType falsity) .nil))

/-- the call of the primitive. -/
abbrev called : Tm := .call 0 [true, true, false] arguments

/-- the same call as an application of the definition. -/
abbrev applied : Tm := apps (.const 0) [true, true, false] arguments

/-- the signature: the partial constant and a run fact about the call. -/
def stages : Stages := [.fact called 7, yesBlock]

/-- the block of the partial constant is well-formed. -/
theorem block_formed : WellFormed strict base [yesBlock] := by
  have bool := fun Γ => (boolRules (S := base.program.sig) rfl Γ)
  refine .partials (.base formed) (by simp) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, (test_form rfl _).source rfl⟩,
      (Judg.lam (bool _).1 (bool _).1 (bool _).2.2).source rfl⟩
  · exact (Judg.lam (bool _).1 (bool _).1 (bool _).2.1).source rfl
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-- the arguments are typed along the telescope of the primitive. -/
theorem arguments_typed (Γ : Ctx) :
    Judge strict base [yesBlock] Γ (.fields arguments (bound twice.types) blank) := by
  have bool := fun Γ => (boolRules (S := base.program.sig) rfl Γ)
  have name : ∀ Δ, Judge strict base [yesBlock] Δ (.typed (.const 1) testType) := fun Δ =>
    .partialConst (d := ⟨1, testType, .lam true boolType falsity, .lam true boolType truth⟩) rfl
  have type : ∀ Δ, Judge strict base [yesBlock] Δ (.typed boolType (.sort 0)) :=
    fun Δ => (bool Δ).1.source rfl
  have no : Judge strict base [yesBlock] Γ (.typed falsity boolType) := (bool Γ).2.2.source rfl
  have inner : Judge strict base [yesBlock] (boolType :: Γ)
      (.typed (.app true (.const 1) (.var 0)) boolType) := (name _).app (.var .here)
  exact .cons (.lam (type _) (type _) inner) (.cons no (.cons (.refl (type _) no) .nil))

/-- **the call is a boolean**, by the rule of the paper. -/
theorem called_typed (Γ : Ctx) : Judge strict base [yesBlock] Γ (.typed called boolType) :=
  Offered.typed (q := twice) (block_formed.offers offered) (arguments_typed Γ)

/-- **the call is equal to the term at the arguments**, by the rule of the paper: two calls of the
callback. -/
theorem called_unfolds (Γ : Ctx) : Judge strict base [yesBlock] Γ
    (.equal called (.app true callback (.app true callback falsity)) boolType) :=
  Offered.unfolds (q := twice) (block_formed.offers offered) block_formed.closedTypes
    (arguments_typed Γ)

/-- **the run of the call**: seven steps and two unfoldings of the partial constant, both inside the
body of the primitive. -/
theorem called_runs : Succeeds strict base [yesBlock] called 7 7 2 := by
  refine ⟨.hprim 0 (.pair (.lam (.app (.glob (.part 1)) (.var 0)))
    (.pair (.con (tag 0 0 0) .nil) .nil)), rfl, ?_, by decide⟩
  exact eval_sound (machine base [yesBlock]) 20 .nil _ _ _ _ rfl

/-- **the run of the application** of the definition returns the same value with the same unfoldings
and has two more steps, one for each retained argument. -/
theorem applied_runs : Succeeds strict base [yesBlock] applied 9 9 2 := by
  refine ⟨.app (.app (.glob (totalName 0)) (.lam (.app (.glob (.part 1)) (.var 0))))
    (.con (tag 0 0 0) .nil), rfl, ?_, by decide⟩
  exact eval_sound (machine base [yesBlock]) 20 .nil _ _ _ _ rfl

/-- **a well-formed signature with a run fact about a call of a higher-order primitive.** -/
theorem stages_formed : WellFormed strict base stages :=
  .fact block_formed (called_typed _) (by simp [Tm.Scoped]) (by simp [Erasable]) called_runs

/-- the run fact proves that the call returns `True`. -/
theorem called_true (Γ : Ctx) :
    Judge strict base stages Γ (.typed (.byRun 1) (.id boolType called truth)) := by
  obtain ⟨e, code, run, small⟩ := called_runs
  exact .byRun .here (called_typed _) (by simp [Tm.Scoped]) code run small

/-- **the signature is conservative over its base**, a base with a higher-order primitive. -/
theorem stages_conservative : Conservative strict base stages := conservative stages_formed

/-- **the signature is consistent.** -/
theorem stages_consistent (t : Tm) : ¬ Judge strict base stages [] (.typed t .void) :=
  consistent stages_formed t

/-- **the interpretation with witnesses does not justify the fact**: at depth zero the callback
returns `False`. so the callbacks of the primitive count for the depth. -/
theorem depth_zero : ¬ Justified base (fun _ => 0) stages := by
  intro just
  have right : Judg base.program.sig []
      (.equal (called.close (unrolling (fun _ => 0) [yesBlock])) truth boolType) := just .here
  have same : called.close (unrolling (fun _ => 0) [yesBlock]) =
      .call 0 [true, true, false] (.cons (.lam true boolType
        (.app true (.lam true boolType falsity) (.var 0)))
        (.cons falsity (.cons (.refl boolType falsity) .nil))) := rfl
  rw [same] at right
  have bool := fun Γ => (boolRules (S := base.program.sig) rfl Γ)
  have constant : ∀ {Γ t}, Judg base.program.sig Γ (.typed t boolType) →
      Judg base.program.sig Γ (.equal (.app true (.lam true boolType falsity) t) falsity
        boolType) := fun d => .beta (B := boolType) (bool _).1 (bool _).1 (bool _).2.2 d
  have inner : ∀ Γ, Judg base.program.sig (boolType :: Γ)
      (.typed (.app true (.lam true boolType falsity) (.var 0)) boolType) := fun Γ =>
    .app (B := boolType) (.lam (bool _).1 (bool _).1 (bool _).2.2) (.var .here)
  have args : Judg base.program.sig [] (.fields (.cons (.lam true boolType
      (.app true (.lam true boolType falsity) (.var 0)))
      (.cons falsity (.cons (.refl boolType falsity) .nil))) (bound twice.types) blank) :=
    .cons (.lam (bool _).1 (bool _).1 (inner _)) (.cons (bool _).2.2
      (.cons (.refl (bool _).1 (bool _).2.2) .nil))
  have function : ∀ {t}, Judg base.program.sig [] (.typed t boolType) →
      Judg base.program.sig [] (.equal (.app true (.lam true boolType
        (.app true (.lam true boolType falsity) (.var 0))) t) falsity boolType) := fun d =>
    .trans (.beta (B := boolType) (bool _).1 (bool _).1 (inner _) d) (constant d)
  have whole := offered.unfolds args
  have wrong : Judg base.program.sig [] (.equal falsity truth boolType) :=
    .trans (.symm (.trans whole (function
      (.app (B := boolType) (.lam (bool _).1 (bool _).1 (inner _)) (bool _).2.2)))) right
  exact absurd ((formed.pureTheorem _ .base).kernel.disjoint wrong) (by decide)

end LambdaP.Full.Stages.ExampleCall
