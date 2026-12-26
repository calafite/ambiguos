/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Equivalence
import LambdaP.Stages.Tight
import LambdaP.Open.IndexedTable
import LambdaP.Run

/-!
# an example with tables, an indexed family and mutual partial constants

the base has a table on the booleans, the lists with an index, and then a table which reads the
    lists.
the block has three constants. two call each other, loop on some inputs and disagree with their
witnesses, and the third is a list with an index. a total definition with an erased and a retained
proof argument uses the block and both tables. the second run fact uses the first through a
definition. the example meets every hypothesis of the theorems, and the last section gives
    signatures
which the calculus refuses.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.ExampleTable

open LambdaP.Full.PlainExamples
open LambdaP.Full.IndexedExamples (vecFamily vec_checked)
open LambdaP.Full.IndexedTable (onEmpty onEmpty_checked emptyList empty_typed)
open LambdaP.Full.Stages.Tight (natType zero succ numeral testType motive clause Naturals natCode)
open LambdaP.Full.Computation (naturals)

variable {S : Signature} {Γ : Ctx}

/-! ## the base -/

/-- the booleans, a table on them, the natural numbers and the lists with an index. -/
def lists : Signature := (extended.family 1 naturals).family 2 vecFamily

/-- the lists are in declaration order. -/
theorem lists_ordered : Ordered lists :=
  .family (.family (.operation (.family .empty rfl (bool_checked _)) rfl toLit_checked) rfl
    (Computation.checked _)) rfl (vec_checked _)

/-- the runtime tables: `true` has the literal one, and the empty list the literal seven. -/
def tables : Nat → Val → Option Val
  | 0, .pair (.con t .nil) .nil => if t = tag 0 0 1 then some (.lit 1) else none
  | 1, .pair (.con t .nil) .nil => if t = tag 2 0 0 then some (.lit 7) else none
  | _, _ => none

/-- the base, with a table which reads the lists after them. -/
def base : Base := ⟨⟨lists.operation 1 (onEmpty 2), fun _ => none⟩, tables⟩

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := .operation (.family (.family (.operation (.family .empty rfl (bool_checked _)) rfl
    toLit_checked) rfl (Computation.checked _)) rfl (vec_checked _)) rfl
      (onEmpty_checked lists_ordered rfl)
  booleans := rfl
  tables := by
    intro o v w entry
    change tables o v = some w at entry
    unfold tables at entry
    split at entry
    · split at entry
      · rename_i eq
        cases entry; subst eq
        exact ⟨toLit, .cons (.con 0 0 1 .nil .nil) .nil, .lit 1, rfl,
          .cons (.con (F := boolFamily) (C := ⟨[], .nil⟩) rfl rfl rfl (by simp) trivial trivial
            .nil) .nil, rfl, .lit⟩
      · cases entry
    · split at entry
      · rename_i eq
        cases entry; subst eq
        exact ⟨onEmpty 2, .cons (emptyList 2) .nil, .lit 7, rfl,
          .cons (.con (F := vecFamily) (C := ⟨[], .cons (.lit 0) .nil⟩) rfl rfl rfl (by simp)
            ⟨trivial, trivial⟩ trivial .nil) .nil, rfl, .lit⟩
      · cases entry
    · cases entry

/-- the natural numbers are in every prefix. -/
theorem nat_in (r : Stages) : Naturals (load base r).sig :=
  ⟨by rw [(load_tables base r).1]; rfl, by rw [(load_tables base r).1]; rfl⟩

/-! ## a structural block: a case with two branches -/

/-- the recursor with a test for each constructor. -/
abbrev split (z f t : Tm) : Tm :=
  .elim 1 0 .nil (.cons motive .nil) (.cons (.app true z zero) (.cons (clause f) .nil)) .nil t

/-- the structural block, with the two tests as fixed arguments. -/
def casesBlock : Block :=
  ⟨0, 1, [(true, testType), (true, testType)], .nil, .cons motive .nil,
    .cons (.app true (.var 1) zero) (.cons (clause (.var 0)) .nil)⟩

/-- the type of the block. -/
abbrev casesType : Tm := .pi true testType (.pi true testType testType)

/-- the kernel term of the block. -/
abbrev casesBody : Tm :=
  .lam true testType (.lam true testType (.lam true natType (split (.var 2) (.var 1) (.var 0))))

/-- the recursor is a boolean. -/
theorem split_typed (h : Naturals S) {z f t : Tm} (dz : Judg S Γ (.typed z testType))
    (df : Judg S Γ (.typed f testType)) (dt : Judg S Γ (.typed t natType)) :
    Judg S Γ (.typed (split z f t) boolType) := by
  have step : Judg S Γ (.typed (clause f) (.pi true natType
      (.pi true (.app true motive (.var 0)) (.app true motive (succ (.var 1)))))) :=
    .conv (h.clause df) (.piCong (.reflexive (h.type _)) (.piCong
      (.symm (h.at_motive (.var .here)))
      (.symm (h.at_motive (h.succ (.var (.there .here)))))))
  exact .conv (.elim (F := naturals) (l := 0) (motive := motive) h.numbers rfl rfl .nil
    (.cons (.lam (h.type _) .sort (h.bool _)) .nil)
    (.cons (.conv (.app (B := boolType) dz (h.zero _)) (.symm (h.at_motive (h.zero _))))
      (.cons step .nil)) .nil dt) (h.at_motive dt)

/-- the kernel term is typed. -/
theorem cases_typed (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed casesBody casesType) :=
  .lam (h.test _) (.pi (i := 0) (j := 0) (h.test _) (h.test _)) (.lam (h.test _) (h.test _)
    (.lam (h.type _) (h.bool _) (split_typed h (.var (.there (.there .here)))
      (.var (.there .here)) (.var .here))))

/-- the block has a type. -/
theorem cases_form (h : Naturals S) (Γ : Ctx) : Judg S Γ (.typed casesType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.test _) (.pi (i := 0) (j := 0) (h.test _) (h.test _))

/-- the stage of the structural block. -/
def r0 : Stages := [.block casesBlock fun _ => casesType]

/-- the structural block is well-formed. -/
theorem r0_formed : WellFormed strict base r0 := by
  refine .block (F := naturals) (.base formed) rfl ?_
  intro j M h
  cases j with
  | succ j => cases j <;> cases h
  | zero =>
    cases h
    have nat := nat_in []
    refine ⟨⟨rfl, rfl⟩, ⟨⟨0, (cases_form nat []).source rfl⟩, (cases_typed nat []).source rfl⟩, ?_,
        rfl⟩
    change Erasable _ casesBody
    simp [Erasable, Tm.rename]

/-! ## the partial block -/

/-- a call of the first constant. -/
abbrev ping (t : Tm) : Tm := .app true (.const 1) t

/-- a call of the second constant. -/
abbrev pong (t : Tm) : Tm := .app true (.const 2) t

/-- a body by cases on a number. -/
abbrev onCases (z f : Tm) : Tm :=
  .lam true natType (.app true (.app true (.app true (.const 0) (.lam true natType z))
    (.lam true natType f)) (.var 0))

/-- `ping Zero = True`, `ping (Succ m) = pong m`. -/
abbrev pingBody : Tm := onCases truth (pong (.var 0))

/-- `pong Zero = pong Zero`, `pong (Succ m) = ping m`. -/
abbrev pongBody : Tm := onCases (pong (.var 0)) (ping (.var 0))

/-- the witness of both tests. -/
abbrev never : Tm := .lam true natType falsity

/-- the lists of literals of length one. -/
abbrev vecType : Tm := .data 2 0 (.cons .litTy .nil) (.cons (.lit 1) .nil)

/-- the witness of the list. -/
abbrev vecWitness : Tm := .con 2 0 1 (.cons .litTy .nil)
  (.cons (.lit 0) (.cons (.lit 5) (.cons (.con 2 0 0 (.cons .litTy .nil) .nil) .nil)))

/-- the first constant. -/
abbrev dPing : Partial := ⟨1, testType, never, pingBody⟩

/-- the second constant. -/
abbrev dPong : Partial := ⟨2, testType, never, pongBody⟩

/-- a list with an index, whose body calls itself. -/
abbrev dVec : Partial := ⟨3, vecType, vecWitness, .const 3⟩

/-- the partial block. -/
def block : List Partial := [dPing, dPong, dVec]

/-- the prefix with the block. -/
def r1 : Stages := .partials block :: r0

/-- the names in scope after the block. -/
structure Scope (r : Stages) : Prop where
  cases : (load base r).sig.definitions 0 = some (casesType, casesBody)
  ping : opaques r 1 = some dPing
  pong : opaques r 2 = some dPong

section
variable {r : Stages}

/-- the natural numbers are a type at every stage. -/
theorem N (r : Stages) (Γ : Ctx) : Judge strict base r Γ (.typed natType (.sort 0)) :=
  ((nat_in r).type Γ).source rfl

/-- the booleans are a type at every stage. -/
theorem T (r : Stages) (Γ : Ctx) : Judge strict base r Γ (.typed boolType (.sort 0)) :=
  ((nat_in r).bool Γ).source rfl

/-- `true` is a boolean at every stage. -/
theorem yes (r : Stages) (Γ : Ctx) : Judge strict base r Γ (.typed truth boolType) :=
  (boolRules (nat_in r).booleans Γ).2.1.source rfl

/-- `false` is a boolean at every stage. -/
theorem no (r : Stages) (Γ : Ctx) : Judge strict base r Γ (.typed falsity boolType) :=
  (boolRules (nat_in r).booleans Γ).2.2.source rfl

/-- a test applied to a number is a boolean. -/
theorem call {f a : Tm} (df : Judge strict base r Γ (.typed f testType))
    (da : Judge strict base r Γ (.typed a natType)) :
    Judge strict base r Γ (.typed (.app true f a) boolType) := by
  have out := Judge.app df da
  exact out

/-- a call of the first constant is a boolean. -/
theorem ping_typed (h : Scope r) {t : Tm} (dt : Judge strict base r Γ (.typed t natType)) :
    Judge strict base r Γ (.typed (ping t) boolType) :=
  call (.partialConst (d := dPing) h.ping) dt

/-- a call of the second constant is a boolean. -/
theorem pong_typed (h : Scope r) {t : Tm} (dt : Judge strict base r Γ (.typed t natType)) :
    Judge strict base r Γ (.typed (pong t) boolType) :=
  call (.partialConst (d := dPong) h.pong) dt

/-- a body by cases is a test. -/
theorem onCases_typed (h : Scope r) {z f : Tm}
    (dz : Judge strict base r (natType :: natType :: Γ) (.typed z boolType))
    (df : Judge strict base r (natType :: natType :: Γ) (.typed f boolType)) :
    Judge strict base r Γ (.typed (onCases z f) testType) := by
  have nat := nat_in r
  have head : Judge strict base r (natType :: Γ) (.typed (.const 0) casesType) := by
    have out : Judg (load base r).sig (natType :: Γ) (.typed (.const 0) casesType) :=
      .const h.cases (by simp [Tm.Scoped]) (cases_typed nat []).scoped (cases_form nat _)
        (cases_typed nat _)
    exact out.source rfl
  have one := Judge.app head (.lam (N r _) (T r _) dz)
  have two := Judge.app one (.lam (N r _) (T r _) df)
  exact .lam (N r _) (T r _) (call two (.var .here))
end

/-- the witness is a test. -/
theorem never_typed (r : Stages) : Judge strict base r [] (.typed never testType) :=
  .lam (N r _) (T r _) (no r _)

/-- the type of the list is a type. -/
theorem vec_form {S : Signature} (h : S.families 2 = some vecFamily) :
    Judg S [] (.typed vecType (.sort 0)) :=
  (vec_checked S).form h rfl (.cons .litTy .nil) (.cons .lit .nil)

/-- the witness of the list is typed. -/
theorem vec_witness {S : Signature} (h : S.families 2 = some vecFamily) :
    Judg S [] (.typed vecWitness vecType) := by
  refine .con (F := vecFamily) (C := ⟨[.ordinary true .litTy, .ordinary true (.var 1),
    .recursive true [] 0 (.cons (.var 1) .nil)], .cons (.lit 1) .nil⟩) h rfl rfl
    (.cons .litTy .nil) (.cons .lit (.cons .lit (.cons ?_ .nil))) (vec_form h)
  exact .con (F := vecFamily) (C := ⟨[], .cons (.lit 0) .nil⟩) h rfl rfl (.cons .litTy .nil) .nil
    ((vec_checked S).form h rfl (.cons .litTy .nil) (.cons .lit .nil))

/-- the names after the block. -/
theorem s1 : Scope r1 := ⟨rfl, rfl, rfl⟩

/-- the partial block is well-formed. -/
theorem r1_formed : WellFormed strict base r1 := by
  refine .partials r0_formed (by simp [block]) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at m <;>
    rcases m with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨0, ((nat_in r0).test []).source rfl⟩, never_typed _⟩
  · exact ⟨⟨0, ((nat_in r0).test []).source rfl⟩, never_typed _⟩
  · exact ⟨⟨0, (vec_form rfl).source rfl⟩, (vec_witness rfl).source rfl⟩
  · exact onCases_typed s1 (yes _ _) (pong_typed s1 (.var .here))
  · exact onCases_typed s1 (pong_typed s1 (.var .here)) (ping_typed s1 (.var .here))
  · exact .partialConst (d := dVec) rfl
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-! ## the first run fact, two definitions and the second run fact -/

/-- the number two. -/
abbrev two : Tm := numeral 2

/-- the number one. -/
abbrev one : Tm := numeral 1

/-- the statement of the first run fact. -/
abbrev claim : Tm := .id boolType (ping two) truth

/-- the fact records exactly its cost. -/
def r2 : Stages := .fact (ping two) 24 :: r1

/-- the run of the first fact: 24 steps and three unfoldings. -/
theorem ping_runs : Succeeds strict base r1 (ping two) 24 24 3 := by
  refine ⟨_, rfl, ?_, by decide⟩
  have computed : eval (machine base r1) 60 .nil (.app (.glob (.part 1)) (natCode 2)) =
      some (trueValue, 24, 3) := rfl
  exact eval_sound _ _ _ _ _ _ _ computed

/-- numerals are natural numbers at every stage. -/
theorem num (r : Stages) (Γ : Ctx) (n : Nat) :
    Judge strict base r Γ (.typed (numeral n) natType) := ((nat_in r).numeral Γ n).source rfl

/-- the first run fact is well-formed. -/
theorem r2_formed : WellFormed strict base r2 :=
  .fact r1_formed (ping_typed s1 (num _ _ 2)) (by simp [Tm.Scoped, numeral])
    (by simp [Erasable, numeral]) ping_runs

/-- the statement of the first fact is a type. -/
theorem claim_form {r : Stages} (h : Scope r) (Γ : Ctx) :
    Judge strict base r Γ (.typed claim (.sort 0)) :=
  .id (T r _) (ping_typed h (num _ _ 2)) (yes r _)

/-- the first fact proves its statement at every later stage. -/
theorem first_fact {r : Stages} (f : HasFact r 2 r1 (ping two) 24) (Γ : Ctx) :
    Judge strict base r Γ (.typed (.byRun 2) claim) := by
  obtain ⟨e, he, run, le⟩ := ping_runs
  exact .byRun f (ping_typed s1 (num _ _ 2)) (by simp [Tm.Scoped, numeral]) he run le

/-- a definition which names the first run fact. -/
def r3 : Stages := .total 5 claim (.byRun 2) :: r2

/-- the names after the first fact. -/
theorem s2 : Scope r2 := ⟨rfl, rfl, rfl⟩

/-- the names after the definition of the fact. -/
theorem s3 : Scope r3 := ⟨rfl, rfl, rfl⟩

/-- the definition of the fact is well-formed. -/
theorem r3_formed : WellFormed strict base r3 :=
  .total r2_formed ⟨rfl, rfl⟩ ⟨⟨0, claim_form s2 _⟩, first_fact .here _⟩ ⟨by simp [Erasable], rfl⟩

/-- a boolean by cases on a literal: the given one at one literal, and `false` elsewhere. -/
abbrev caseOn (v : Nat) (b s : Tm) : Tm :=
  .litCase (.lam true .litTy boolType) (.branch v b .nil) falsity s

/-- the type of the gate. -/
abbrev gateType : Tm := .pi false claim (.pi true claim (.pi true boolType boolType))

/-- the body of the gate, with an erased proof, a retained proof and a boolean. it reads both
    tables,
and it calls the block when they return one and seven. -/
abbrev gateBody : Tm := .lam false claim (.lam true claim (.lam true boolType
  (caseOn 1 (caseOn 7 (ping zero) (.prim 1 (.cons (emptyList 2) .nil)))
    (.prim 0 (.cons (.var 0) .nil)))))

/-- the prefix of the second fact. -/
def r4 : Stages := .total 4 gateType gateBody :: r3

/-- the names after the gate. -/
theorem s4 : Scope r4 := ⟨rfl, rfl, rfl⟩

/-- a case on a literal is a boolean. -/
theorem caseOn_typed {r : Stages} {v : Nat} {b t : Tm}
    (db : Judge strict base r Γ (.typed b boolType)) (dt : Judge strict base r Γ (.typed t .litTy))
        :
    Judge strict base r Γ (.typed (caseOn v b t) boolType) := by
  have at_ : ∀ {t}, Judge strict base r Γ (.typed t .litTy) → Judge strict base r Γ
      (.equal (.app true (.lam true .litTy boolType) t) boolType (.sort 0)) := by
    intro t dt
    have out := Judge.beta (k := true) (.litTy (Γ := Γ)) (.sort (i := 0)) (T r _) dt
    exact out
  refine .conv (.litCase (i := 0) ⟨rfl, trivial⟩ (.lam .litTy .sort (T r _)) (fun v body f => ?_)
    (fun v _ => .conv (no r _) (.symm (at_ .lit))) dt) (at_ dt)
  simp only [Tm.find] at f
  split at f
  · cases f; exact .conv db (.symm (at_ .lit))
  · cases f

/-- the gate is typed. -/
theorem gate_typed {r : Stages} (h : Scope r) :
    Judge strict base r [] (.typed gateBody gateType) := by
  refine .lam (claim_form h _) (.pi (i := 0) (j := 0) (claim_form h _)
    (.pi (i := 0) (j := 0) (T r _) (T r _))) (.lam (claim_form h _)
      (.pi (i := 0) (j := 0) (T r _) (T r _)) (.lam (T r _) (T r _) (caseOn_typed (caseOn_typed
        (ping_typed h (((nat_in r).zero _).source rfl)) ?_) ?_)))
  · refine .prim (p := onEmpty 2) (by rw [(load_tables base r).2]; rfl) (.cons ?_ .nil) .litTy
    exact (empty_typed (by rw [(load_tables base r).1]; rfl)).source rfl
  · exact .prim (p := toLit) (by rw [(load_tables base r).2]; rfl) (.cons (.var .here) .nil) .litTy

/-- the gate has a type. -/
theorem gate_form {r : Stages} (h : Scope r) :
    Judge strict base r [] (.typed gateType (.sort 0)) :=
  .pi (i := 0) (j := 0) (claim_form h _) (.pi (i := 0) (j := 0) (claim_form h _)
    (.pi (i := 0) (j := 0) (T r _) (T r _)))

/-- the gate is well-formed. -/
theorem r4_formed : WellFormed strict base r4 :=
  .total r3_formed ⟨rfl, rfl⟩ ⟨⟨0, gate_form s3⟩, gate_typed s3⟩
    ⟨by refine ⟨?_, ?_, fun _ => rfl⟩ <;> simp [Erasable, numeral], rfl⟩

/-- the second boolean passes the named proof twice, erased and retained. -/
abbrev test : Tm :=
  .app true (.app true (.app false (.const 4) (.const 5)) (.const 5)) (pong one)

/-- the second boolean is typed. -/
theorem test_typed : Judge strict base r4 [] (.typed test boolType) := by
  have gate : Judge strict base r4 [] (.typed (.const 4) gateType) :=
    .const (body := gateBody) rfl (gate_form s4).scoped (gate_typed s4).scoped (gate_form s4)
      (gate_typed s4)
  have proof : Judge strict base r4 [] (.typed (.const 5) claim) :=
    .const (body := .byRun 2) rfl (claim_form s4 []).scoped trivial (claim_form s4 _)
      (first_fact (.there (.there .here)) _)
  exact Judge.app (Judge.app (Judge.app gate proof) proof) (pong_typed s4 (num _ _ 1))

/-- the whole signature. -/
def own : Stages := .fact test 100 :: r4

/-- the code of the second boolean keeps one of the two proofs. -/
theorem test_code : sourceCode base r4 test = some (.app (.app (.glob (totalName 4))
    (.glob (totalName 5))) (.app (.glob (.part 2)) (natCode 1))) := rfl

/-- the code of the gate. -/
def gateCode : Expr :=
  .lam (.lam (.case (.prim 0 (.pair (.var 0) .nil))
    (.alt 1 (.case (.prim 1 (.pair (.con (tag 2 0 0) .nil) .nil))
      (.alt 7 (.app (.glob (.part 1)) (natCode 0)) (.dflt (.con (tag 0 0 0) .nil))))
      (.dflt (.con (tag 0 0 0) .nil)))))

/-- the compiled gate. -/
theorem gate_code : (machine base r4).globals (totalName 4) = some gateCode := rfl

/-- the compiled proof is the placeholder. -/
theorem proof_code : (machine base r4).globals (totalName 5) = some .unit := rfl

/-- the run of the second fact. -/
theorem test_runs : Succeeds strict base r4 test 100 32 3 := by
  refine ⟨_, test_code, ?_, by decide⟩
  have argument : eval (machine base r4) 60 .nil (.app (.glob (.part 2)) (natCode 1)) =
      some (trueValue, 16, 2) := rfl
  have branch : eval (machine base r4) 60 (.pair trueValue (.pair .erased .nil))
      (.app (.glob (.part 1)) (natCode 0)) = some (trueValue, 8, 1) := rfl
  exact .app (s₁ := 3) (u₁ := 0) (s₂ := 16) (u₂ := 2) (s₃ := 12) (u₃ := 1)
    (.app (s₁ := 1) (u₁ := 0) (s₂ := 1) (u₂ := 0) (s₃ := 0) (u₃ := 0)
      (.glob (name := totalName 4) (s := 0) (u := 0) gate_code .lam)
      (.glob (name := totalName 5) (s := 0) (u := 0) proof_code .unit) .lam)
    (eval_sound _ _ _ _ _ _ _ argument)
    (.caseLit (s₁ := 1) (u₁ := 0) (s₂ := 10) (u₂ := 1) (value := 1)
      (.prim (s := 0) (u := 0) (.pair (.var rfl) .nil) (.pair (.con .nil) .nil) rfl) rfl
      (.caseLit (s₁ := 1) (u₁ := 0) (s₂ := 8) (u₂ := 1) (value := 7)
        (.prim (s := 0) (u := 0) (.pair (.con .nil) .nil) (.pair (.con .nil) .nil) rfl) rfl
        (eval_sound _ _ _ _ _ _ _ branch)))

/-- **every condition of the calculus holds at once.** -/
theorem own_formed : WellFormed strict base own :=
  .fact r4_formed test_typed (by simp [Tm.Scoped, numeral]) (by simp [Erasable, numeral]) test_runs

/-! ## the theorems at the example -/

/-- the signature is consistent. -/
theorem own_consistent (t : Tm) : ¬ Judge strict base own [] (.typed t .void) :=
  consistent own_formed t

/-- the signature is conservative over its base. -/
theorem own_conservative : Conservative strict base own := conservative own_formed

/-- the signature has two run facts. -/
theorem facts {i : Nat} {earlier : Stages} {b : Tm} {n : Nat} (f : HasFact own i earlier b n) :
    (earlier = r4 ∧ b = test) ∨ (earlier = r1 ∧ b = ping two) := by
  cases f with
  | here => exact .inl ⟨rfl, rfl⟩
  | there f => cases f with
    | there f => cases f with
      | there f => cases f with
        | here => exact .inr ⟨rfl, rfl⟩
        | there f => cases f with
          | there f => cases f with
            | there f => cases f

/-- every recorded run has three partial unfoldings. -/
theorem bound {i : Nat} {earlier : Stages} {b : Tm} {n s u : Nat} (f : HasFact own i earlier b n)
    (h : Succeeds strict base earlier b n s u) : u ≤ 3 := by
  obtain ⟨e, code, run, _⟩ := h
  rcases facts f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨e', code', run', _⟩ := test_runs
    rw [code] at code'; cases code'
    exact Nat.le_of_eq (Eval.deterministic run run').2.1
  · obtain ⟨e', code', run', _⟩ := ping_runs
    rw [code] at code'; cases code'
    exact Nat.le_of_eq (Eval.deterministic run run').2.1

/-- the interpretation of the paper at depth three. -/
theorem depth_three {Γ : Ctx} {J : Form} (d : Judge strict base own Γ J) :
    Judg (uniformTarget base 3 own).sig (closeCtx (uniform 3 own) Γ) (J.close (uniform 3 own)) :=
  (conservativity own_formed bound).2.1 d

/-- at depth zero the first fact is not justified: the witnesses disagree with the bodies. -/
theorem depth_zero : ¬ Justified base (fun _ => 0) own := by
  intro just
  have wrong := just (.there (.there (.there .here)))
  have nat : Naturals (target base (fun _ => 0) r1).sig := ⟨rfl, rfl⟩
  have value : Judg (target base (fun _ => 0) r1).sig []
      (.equal (.app true never two) falsity boolType) :=
    .beta (B := boolType) (nat.type _) (nat.bool _) (boolRules nat.booleans _).2.2 (nat.numeral _ 2)
  have both := Judg.trans (.symm value) wrong
  have un : Unrolled strictRun base (fun _ => 0) r1 :=
    WellFormed.unrolled (run := strictRun) r1_formed (NoFacts.justified (by
      intro _ _ _ _ f
      cases f with | there f => cases f with | there f => cases f))
  have bad : Judg (target base (fun _ => 0) r1).sig [] (.typed (.app true refute reflTrue) .void) :=
    .app (B := .void) (refute_typed nat.booleans) (.conv (.refl (nat.bool _)
      (boolRules nat.booleans _).2.1) (.idCong (.reflexive (nat.bool _)) (.symm both)
        (.reflexive (boolRules nat.booleans _).2.1)))
  obtain ⟨w, dw⟩ := un.defines.conservative formed.pure.ordered ⟨0, .void⟩ bad
  exact (formed.pureTheorem _ .base).kernel.consistent dw

/-- **adequacy at the example**: the interpretation of `pong one` is `True`, though the witness of
the constant returns `False`. -/
theorem pong_true (k : Nat) (big : 3 ≤ k) : Judg (uniformTarget base k own).sig []
    (.equal ((pong one).close (uniform k own)) truth boolType) := by
  have s5 : Scope own := ⟨rfl, rfl, rfl⟩
  obtain ⟨s, computed⟩ : ∃ s, eval (machine base own) 60 .nil
      (.app (.glob (.part 2)) (natCode 1)) = some (trueValue, s, 2) := ⟨_, rfl⟩
  have found : base.program.sig.families 0 = some boolFamily := rfl
  have kernel := (formed.pureTheorem _ .base).kernel
  have out := adequacy own_formed (k := k)
    (WellFormed.deep_of_bound own_formed fun f h => Nat.le_trans (bound f h) big)
    (boolObservation found) (kernel.boolDecoding found) (pong_typed s5 (num _ _ 1))
    (by simp [Erasable, numeral]) (e := .app (.glob (.part 2)) (natCode 1)) rfl
    (eval_sound _ _ _ _ _ _ _ computed) (by omega) (.con .nil)
  have : boolQuote trueValue = truth := by simp [boolQuote]
  rwa [this] at out

/-! ## signatures which must be refused -/

/-- **a budget which is one step too small.** -/
theorem small_budget (n : Nat) (small : n < 24) : ¬ WellFormed strict base
    (.fact (ping two) n :: r1) := by
  intro wf
  cases wf with
  | fact _ _ _ _ success =>
    obtain ⟨e, code, run, le⟩ := success
    obtain ⟨e', code', run', _⟩ := ping_runs
    rw [code] at code'; cases code'
    have := (Eval.deterministic run run').1
    omega

/-- **a fact which is false for the witness and the kernel but true at runtime is admitted, and a
fact which is true for the witness alone is refused**: the machine runs bodies. `never` is the
witness, and the block with `flipped` roles returns `False`. -/
def swapped : Stages := [.partials [⟨1, boolType, truth, falsity⟩]]

theorem witness_not_run (n : Nat) : ¬ WellFormed strict base (.fact (.const 1) n :: swapped) := by
  intro wf
  cases wf with
  | fact _ _ _ _ success =>
    obtain ⟨e, code, run, _⟩ := success
    have shape : sourceCode base swapped (.const 1) = some (.glob (.part 1)) := rfl
    rw [shape] at code; cases code
    cases run with
    | glob found body =>
      have : (machine base swapped).globals (.part 1) = some (.con (tag 0 0 0) .nil) := rfl
      rw [this] at found; cases found
      cases body

/-- **the program `selfRun` of the paper**: a boolean whose body matches on a run fact about itself.
no number of the inner fact and no prefix make it well-formed. -/
abbrev selfBody (i : Nat) : Tm :=
  .jElim boolType (.const 1) (.lam true boolType (.lam true (.id boolType (.const 1) (.var 0))
    boolType)) truth truth (.byRun i)

/-- the proof of a typed elimination is typed. -/
theorem jInv {S : Signature} {Γ : Ctx} {A x P d y q T : Tm}
    (h : Judg S Γ (.typed (.jElim A x P d y q) T)) : Judg S Γ (.typed q (.id A x y)) := by
  generalize shape : Form.typed (.jElim A x P d y q) T = J at h
  induction h generalizing T <;> cases shape
  case jElim => assumption
  case conv => solve_by_elim

/-- the program is refused for every prefix and every number. -/
theorem self_run (r : Stages) (i : Nat) :
    ¬ WellFormed strict base (.partials [⟨1, boolType, falsity, selfBody i⟩] :: r) := by
  intro wf
  cases wf with
  | partials prev _ fresh check bodies _ =>
    obtain ⟨k, deep⟩ := WellFormed.deep (run := strictRun) prev
    have un : Unrolled strictRun base (fun _ => k) r := WellFormed.interpretation prev
      (strict_simulates base) formed.boolAdequate deep
    -- the block at depth zero, over the interpretation of the prefix
    have tr := un.translates.block (M := [⟨1, boolType, falsity, selfBody i⟩]) formed prev.closed
      (prev.keeps _) (fun g h => .inl (prev.base_known h).1) un.defines.extends fresh
      (fun _ => falsity) (fun _ _ _ => by simp [Tm.Scoped])
      (fun d m => (check d m).1.choose_spec.uses.mono (fun _ h => h) fun _ _ => trivial)
      (fun p d h => by
        have := List.mem_singleton.mp (member_mem h).1
        subst this
        exact (formed.bool un.defines.extends []).2.2)
    have body := tr.judg (bodies _ (List.mem_singleton.mpr rfl))
    have proof := jInv body
    have fact : ((unrolling (fun _ => k) r).extend [⟨1, boolType, falsity, selfBody i⟩]
        fun _ => falsity).fact i = reflTrue := unrolling_fact _ _ _
    simp only [Tm.close, fact] at proof
    have found : (target base (fun _ => k) r).sig.families 0 = some boolFamily :=
      un.defines.extends.families rfl
    have wrong := Judg.app (B := .void) (refute_typed found) proof
    obtain ⟨w, dw⟩ := un.defines.conservative formed.pure.ordered ⟨0, .void⟩ wrong
    exact (formed.pureTheorem _ .base).kernel.consistent dw

end LambdaP.Full.Stages.ExampleTable
