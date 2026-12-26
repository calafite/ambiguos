/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Tight

/-!
# a source case and the recursor accept other run facts

the block `q Zero = q Zero`, `q (Succ m) = True` loops at zero only. with a source case the call at
a successor returns `True`, so the fact is accepted. the same block written with the recursor
computes the method for zero and the recursive result first, so no call returns and no fact is
accepted. the two bodies are equal in the kernel.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.SourceCase

open LambdaP.Full.PlainExamples
open LambdaP.Full.Stages.Tight
open LambdaP.Full.Computation (naturals)

/-- the partial constant. -/
abbrev q : Tm := .const 0

/-- the methods: a call at zero, and `True` at a successor. -/
abbrev clauses : Tm :=
  .cons (.app true q zero) (.cons (.lam true natType (.lam true boolType truth)) .nil)

/-- the body as a source case. -/
abbrev caseBody : Tm := .lam true natType
    (.split 1 0 .nil (.cons motive .nil) clauses .nil (.var 0))

/-- the body with the recursor. -/
abbrev recBody : Tm := .lam true natType (.elim 1 0 .nil (.cons motive .nil) clauses .nil (.var 0))

/-- a signature with the constant and one of the two bodies. -/
def block (body : Tm) : Stages := [.partials [⟨0, testType, walkWitness, body⟩]]

/-- the constant is a test in the scope of its block. -/
theorem call (body : Tm) (Γ : Ctx) :
    Judge strict base (block body) Γ (.typed q testType) :=
  .partialConst (d := ⟨0, testType, walkWitness, body⟩) rfl

/-- the methods are typed in the scope of the block. -/
theorem clauses_typed (body : Tm) (Γ : Ctx) : Judge strict base (block body) Γ
    (.fields clauses (methodTele 1 naturals)
      (Tm.spineSub (.cons motive .nil) (Tm.spineSub .nil blank))) := by
  have nat := naturals_in (block body)
  have type : ∀ Δ, Judge strict base (block body) Δ (.typed natType (.sort 0)) :=
    fun Δ => (nat.type Δ).source rfl
  have bool : ∀ Δ, Judge strict base (block body) Δ (.typed boolType (.sort 0)) :=
    fun Δ => (nat.bool Δ).source rfl
  have first : Judge strict base (block body) Γ (.typed (.app true q zero) boolType) :=
    Judge.app (call body _) ((nat.zero _).source rfl)
  have step : Judge strict base (block body) Γ
      (.typed (.lam true natType (.lam true boolType truth))
      (.pi true natType (.pi true (.app true motive (.var 0)) (.app true motive (succ (.var 1))))))
          :=
    .conv (.lam (type _) (.pi (i := 0) (j := 0) (bool _) (bool _)) (.lam (bool _) (bool _)
      ((boolRules nat.booleans _).2.1.source rfl))) (.piCong (.reflexive (type _)) (.piCong
        (.symm ((nat.at_motive (.var .here)).source rfl))
        (.symm ((nat.at_motive (nat.succ (.var (.there .here)))).source rfl))))
  exact .cons (.conv first (.symm ((nat.at_motive (nat.zero _)).source rfl))) (.cons step .nil)

/-- the motive is typed in the scope of the block. -/
theorem motive_typed (r : Stages) (Γ : Ctx) : Judge strict base r Γ
    (.fields (.cons motive .nil) (motiveTele 1 naturals 0 0 naturals.members)
      (Tm.spineSub .nil blank)) := by
  have nat := naturals_in r
  exact .cons ((Judg.lam (nat.type _) .sort (nat.bool _)).source rfl) .nil

/-- a block of one constant is well-formed when its body is typed and has code. -/
theorem block_formed {body : Tm} (typed : Judge strict base (block body) [] (.typed body testType))
    (code : Runnable base (block body) body) : WellFormed strict base (block body) := by
  have nat := naturals_in []
  refine .partials (.base formed) (by simp) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, (nat.test []).source rfl⟩, (Judg.lam (nat.type []) (nat.bool _)
      (boolRules nat.booleans _).2.2).source rfl⟩
  · exact typed
  · exact ⟨⟨by simp [Erasable], rfl⟩, code⟩

/-- the block with a source case is well-formed. -/
theorem case_formed : WellFormed strict base (block caseBody) := by
  have nat := naturals_in (block caseBody)
  refine block_formed (.lam ((nat.type _).source rfl) ((nat.bool _).source rfl) ?_)
    ⟨by simp [Erasable], rfl⟩
  exact .conv (.split (F := naturals) (l := 0) (motive := motive) nat.numbers rfl rfl .nil
    (motive_typed _ _) (clauses_typed _ _) .nil (.var .here))
    ((nat.at_motive (.var .here)).source rfl)

/-- the block with the recursor is well-formed. -/
theorem rec_formed : WellFormed strict base (block recBody) := by
  have nat := naturals_in (block recBody)
  refine block_formed (.lam ((nat.type _).source rfl) ((nat.bool _).source rfl) ?_)
    ⟨by simp [Erasable], rfl⟩
  exact .conv (.elim (F := naturals) (l := 0) (motive := motive) nat.numbers rfl rfl .nil
    (motive_typed _ _) (clauses_typed _ _) .nil (.var .here))
    ((nat.at_motive (.var .here)).source rfl)

/-- the call at a number. -/
abbrev test (n : Nat) : Tm := .app true q (numeral n)

/-- the call at a number is a boolean. -/
theorem test_typed (body : Tm) (n : Nat) :
    Judge strict base (block body) [] (.typed (test n) boolType) :=
  Judge.app (call body _) (((naturals_in (block body)).numeral [] n).source rfl)

/-- a call has code. -/
theorem test_code {body : Tm} (n : Nat) :
    Erasable (load base (block body)).sig (test n) ∧
      sourceCode base (block body) (test n) = some (.app (.glob (.part 0)) (natCode n)) := by
  have num : ∀ m, Erasable (load base (block body)).sig (numeral m) := by
    intro m
    induction m with
    | zero => simp [numeral, Erasable]
    | succ m ih => simp [numeral, Erasable, ih]
  have code : ∀ m, sourceCode base (block body) (numeral m) = some (natCode m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold sourceCode at ih ⊢
      have found : (load base (block body)).sig.families 1 = some naturals := rfl
      simp only [numeral, eraseWith, found, naturals, Option.bind_eq_bind, Option.bind_some,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.map_nil, Arg.kept, ih]
      rfl
  refine ⟨by simp [Erasable, num], ?_⟩
  have here := code n
  unfold sourceCode at here ⊢
  simp only [eraseWith, here]
  rfl

/-- **with a source case the fact at a successor is accepted**, in three steps and one unfolding. -/
theorem case_accepted (n : Nat) :
    WellFormed strict base (.fact (test (n + 1)) 3 :: block caseBody) :=
  .fact case_formed (test_typed _ _) (by simp [Tm.Scoped, numeral_scoped]) (test_code _).1
    ⟨_, (test_code _).2, .app (s₁ := 1) (u₁ := 1) (s₂ := 0) (u₂ := 0) (s₃ := 1) (u₃ := 0)
      (.glob (name := .part 0) (s := 0) (u := 0) (by rfl) .lam) (numeral_runs _ _ _)
      (.caseCon (s₁ := 0) (u₁ := 0) (s₂ := 0) (u₂ := 0) (.var rfl) rfl (.con .nil)),
      Nat.le_refl _⟩

/-- the code of the body with the recursor. -/
def recCode : Expr :=
  .lam (.app (.app (.app (.glob (recName 1 0)) (.app (.glob (.part 0)) (.con (tag 1 0 0) .nil)))
    (.lam (.lam (.con (tag 0 0 1) .nil)))) (.var 0))

/-- the compiled body with the recursor. -/
theorem rec_code : (machine base (block recBody)).globals (.part 0) = some recCode := rfl

/-- no call returns when the body uses the recursor. -/
theorem rec_loops (env : Val) (arg : Expr) (s u : Nat) (v : Val) :
    ¬ Eval (machine base (block recBody)) env (.app (.glob (.part 0)) arg) s u v := by
  induction s using Nat.strongRecOn generalizing env arg u v with
  | ind s shorter =>
    intro ran
    cases ran with
    | app f _ b =>
      cases f with
      | glob found body =>
        rw [rec_code] at found
        cases found
        cases body with
        | lam =>
          cases b with
          | app g _ _ => cases g with
            | app h _ _ => cases h with
              | app _ first _ => exact shorter _ (by omega) _ _ _ _ first

/-- **with the recursor no fact about the constant is accepted**, at any number and budget. -/
theorem rec_refused (n budget : Nat) :
    ¬ WellFormed strict base (.fact (test n) budget :: block recBody) := by
  intro wf
  cases wf with
  | fact _ _ _ _ success =>
    obtain ⟨e, code, run, _⟩ := success
    rw [(test_code n).2] at code
    cases code
    exact rec_loops _ _ _ _ _ run

/-- the two bodies are equal in the kernel. -/
theorem bodies_equal : Judge strict base (block caseBody) []
    (.equal caseBody recBody testType) := by
  have nat := naturals_in (block caseBody)
  have split := Judge.split (F := naturals) (l := 0) (motive := motive) (Γ := [natType])
    (r := block caseBody) nat.numbers rfl rfl .nil (motive_typed _ _) (clauses_typed _ _) .nil
    (.var .here)
  have elim := Judge.elim (F := naturals) (l := 0) (motive := motive) (Γ := [natType])
    (r := block caseBody) nat.numbers rfl rfl .nil (motive_typed _ _) (clauses_typed _ _) .nil
    (.var .here)
  exact .lamCong (.reflexive ((nat.type _).source rfl)) ((nat.bool _).source rfl)
    (.convEq (.splitElim split elim) ((nat.at_motive (.var .here)).source rfl))

end LambdaP.Full.Stages.SourceCase
