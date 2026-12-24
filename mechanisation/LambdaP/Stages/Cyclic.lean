/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Adequacy
import LambdaP.Full.DirectExamples
import LambdaP.Run

/-!
# a run fact inside the block which it runs is inconsistent

the stratification is weakened in one place. a run proof in the body of a partial block may name a
fact whose boolean mentions the block itself. the boolean is checked with the names of the block as
opaque constants and runs with their runtime bodies. in this calculus there is a well-formed
signature in which every run succeeds, with a closed term of the empty type.

the record `D` has a boolean field and a proof that the field is `False`. the partial constant `p`
of this type has the field `True` in its body. its proof is transported along the inner run fact,
which says that the first projection of `p` is `True`, and along the second projection of `p`. the
erasure drops the second projection, so the run does not enter `p` again.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages.Cyclic

open LambdaP.Full.PlainExamples

/-! ## the weaker calculus -/

/-- the scope of the weaker rule: an earlier run fact, or a fact of the table `inner` whose prefix
includes the partial block which is being checked. the numbers of the table are not numbers of
stages in that prefix. -/
def cyclicScope (inner : Nat → Option (Tm × Nat)) (r : Stages) (i : Nat) (earlier : Stages)
    (b : Tm) (budget : Nat) : Prop :=
  HasFact r i earlier b budget ∨
    ((∃ M rest, r = .partials M :: rest) ∧ earlier = r ∧ r.length ≤ i ∧
      inner i = some (b, budget))

/-- **the calculus with cyclic run facts.** the evaluator and every other rule are those of the
paper. -/
def relaxed (inner : Nat → Option (Tm × Nat)) : Calculus := ⟨strictRun, cyclicScope inner⟩

/-! ## transport along a proof of equality of booleans -/

section Transport

variable {K : Calculus} {B : Base} {r : Stages} {Γ : Ctx}

/-- a family of types over the booleans which commutes with substitution and is typed in every
context. -/
structure TypeOver (K : Calculus) (B : Base) (r : Stages) (g : Tm → Tm) : Prop where
  subst : ∀ (σ : Sub) (y : Tm), (g y).subst σ = g (y.subst σ)
  typed : ∀ {Γ y}, Judge K B r Γ (.typed y boolType) → Judge K B r Γ (.typed (g y) (.sort 0))

/-- the motive of a transport which does not use the proof. -/
abbrev overProof (a : Tm) (g : Tm → Tm) : Tm :=
  .lam true boolType (.lam true (.id boolType a (.var 0)) (g (.var 1)))

/-- transport along a proof that `a` equals `y`. -/
abbrev transport (a : Tm) (g : Tm → Tm) (d y q : Tm) : Tm :=
  .jElim boolType a (overProof a g) d y q

/-- the booleans of the source calculus. -/
theorem sourceBool (found : (load B r).sig.families 0 = some boolFamily) (Γ : Ctx) :
    Judge K B r Γ (.typed boolType (.sort 0)) ∧ Judge K B r Γ (.typed truth boolType) ∧
      Judge K B r Γ (.typed falsity boolType) := by
  obtain ⟨a, b, c⟩ := boolRules found Γ
  exact ⟨a.source rfl, b.source rfl, c.source rfl⟩

/-- **transport is typed**, between closed booleans which are typed in every context. -/
theorem transport_typed (found : (load B r).sig.families 0 = some boolFamily) {a : Tm}
    {g : Tm → Tm} (closed : a.Scoped 0) (da : ∀ Γ, Judge K B r Γ (.typed a boolType))
    (over : TypeOver K B r g) {d y q : Tm} (closedRight : y.Scoped 0)
    (dy : ∀ Γ, Judge K B r Γ (.typed y boolType))
    (dq : Judge K B r Γ (.typed q (.id boolType a y))) (dd : Judge K B r Γ (.typed d (g a))) :
    Judge K B r Γ (.typed (transport a g d y q) (g y)) := by
  have bool := fun Γ => (sourceBool (K := K) found Γ).1
  have shut : a.shift = a := closed_rename closed _
  have statement : ∀ Δ, Judge K B r (boolType :: Δ)
      (.typed (.id boolType a (.var 0)) (.sort 0)) :=
    fun _ => .id (bool _) (da _) (.var .here)
  have family : ∀ Δ, Judge K B r (.id boolType a (.var 0) :: boolType :: Δ)
      (.typed (g (.var 1)) (.sort 0)) := fun _ => over.typed (.var (.there .here))
  have motive : Judge K B r Γ (.typed (overProof a g)
      (.pi true boolType (.pi true (.id boolType a (.var 0)) (.sort 0)))) :=
    .lam (bool _) (.pi (i := 0) (j := 1) (statement _) .sort)
      (.lam (statement _) .sort (family _))
  have compute : ∀ {z p : Tm}, z.Scoped 0 → (∀ Γ, Judge K B r Γ (.typed z boolType)) →
      Judge K B r Γ (.typed p (.id boolType a z)) →
      Judge K B r Γ (.equal (.app true (.app true (overProof a g) z) p) (g z) (.sort 0)) := by
    intro z p closedPoint dz dp
    have first := Judge.beta (K := K) (B := B) (r := r) (k := true) (bool Γ)
      (.pi (k := true) (i := 0) (j := 1) (statement _) .sort)
      (.lam (statement _) .sort (family _)) (dz Γ)
    have inst : (Tm.lam true (.id boolType a (.var 0)) (g (.var 1))).inst z =
        .lam true (.id boolType a z) (g z) := by
      simp only [Tm.inst, Tm.subst, closed_subst closed, over.subst]
      rw [show (Sub.cons z Tm.var).up 1 = z from closed_rename closedPoint _]
      rfl
    have instType : (Tm.pi true (.id boolType a (.var 0)) (.sort 0)).inst z =
        .pi true (.id boolType a z) (.sort 0) := by
      simp only [Tm.inst, Tm.subst, closed_subst closed]
      rfl
    rw [inst, instType] at first
    have second := Judge.beta (K := K) (B := B) (r := r) (k := true)
      (.id (bool Γ) (da _) (dz _)) .sort (over.typed (dz _)) dp
    have back : (g z).inst p = g z := by rw [Tm.inst, over.subst, closed_subst closedPoint]
    rw [back] at second
    exact .trans (Judge.appCong first (.reflexive dp)) second
  have base := Judge.conv dd (.symm (compute closed da (.refl (bool _) (da _))))
  have motive' : Judge K B r Γ (.typed (overProof a g)
      (.pi true boolType (.pi true (.id boolType.shift a.shift (.var 0)) (.sort 0)))) := by
    rw [shut]; exact motive
  exact .conv (.jElim (bool _) (da _) (dy _) dq motive' base) (compute closedRight dy dq)

/-- equations with a fixed closed right side are a family over the booleans. -/
theorem equalTo (found : (load B r).sig.families 0 = some boolFamily) {c : Tm}
    (closed : c.Scoped 0) (dc : ∀ Γ, Judge K B r Γ (.typed c boolType)) :
    TypeOver K B r fun y => .id boolType y c :=
  ⟨fun σ y => by simp only [Tm.subst, closed_subst closed],
    fun d => .id (sourceBool found _).1 d (dc _)⟩

/-- equations with a fixed closed left side are a family over the booleans. -/
theorem equalFrom (found : (load B r).sig.families 0 = some boolFamily) {c : Tm}
    (closed : c.Scoped 0) (dc : ∀ Γ, Judge K B r Γ (.typed c boolType)) :
    TypeOver K B r fun y => .id boolType c y :=
  ⟨fun σ y => by simp only [Tm.subst, closed_subst closed],
    fun d => .id (sourceBool found _).1 (dc _) d⟩

/-- symmetry written as a transport of reflexivity. -/
abbrev symmetry (a y q : Tm) : Tm :=
  transport a (fun z => .id boolType z a) (.refl boolType a) y q

/-- symmetry is typed. -/
theorem symmetry_typed (found : (load B r).sig.families 0 = some boolFamily) {a y q : Tm}
    (closed : a.Scoped 0) (da : ∀ Γ, Judge K B r Γ (.typed a boolType)) (closedRight : y.Scoped 0)
    (dy : ∀ Γ, Judge K B r Γ (.typed y boolType))
    (dq : Judge K B r Γ (.typed q (.id boolType a y))) :
    Judge K B r Γ (.typed (symmetry a y q) (.id boolType y a)) :=
  transport_typed found closed da (equalTo found closed da) closedRight dy dq
    (.refl (sourceBool found _).1 (da _))

/-- two proofs about one boolean, joined to a proof that `True` is `False`. the second proof is the
path of the transport, so the erasure drops it. -/
abbrev joined (a isTrue isFalse : Tm) : Tm :=
  transport a (fun z => .id boolType truth z) (symmetry a truth isTrue) falsity isFalse

/-- the joined proof is typed. -/
theorem joined_typed (found : (load B r).sig.families 0 = some boolFamily) {a p q : Tm}
    (closed : a.Scoped 0) (da : ∀ Γ, Judge K B r Γ (.typed a boolType))
    (dp : Judge K B r Γ (.typed p (.id boolType a truth)))
    (dq : Judge K B r Γ (.typed q (.id boolType a falsity))) :
    Judge K B r Γ (.typed (joined a p q) (.id boolType truth falsity)) := by
  have yes := fun Γ => (sourceBool (K := K) found Γ).2.1
  have no := fun Γ => (sourceBool (K := K) found Γ).2.2
  have shut : ∀ c, (Tm.con 0 0 c .nil .nil).Scoped 0 := fun c => by simp [Tm.Scoped]
  exact transport_typed found closed da (equalFrom found (shut 1) yes) (shut 0) no dq
    (symmetry_typed found closed da (shut 1) yes dp)

/-- **two such proofs give a term of the empty type.** -/
theorem absurd_typed (found : (load B r).sig.families 0 = some boolFamily) {a p q : Tm}
    (closed : a.Scoped 0) (da : ∀ Γ, Judge K B r Γ (.typed a boolType))
    (dp : Judge K B r [] (.typed p (.id boolType a truth)))
    (dq : Judge K B r [] (.typed q (.id boolType a falsity))) :
    Judge K B r [] (.typed (.app true refute (symmetry truth falsity (joined a p q))) .void) := by
  have yes := fun Γ => (sourceBool (K := K) found Γ).2.1
  have no := fun Γ => (sourceBool (K := K) found Γ).2.2
  have shut : ∀ c, (Tm.con 0 0 c .nil .nil).Scoped 0 := fun c => by simp [Tm.Scoped]
  have out := Judge.app (K := K) (B := B) (r := r) ((refute_typed (Γ := []) found).source rfl)
    (symmetry_typed found (shut 1) yes (shut 0) no (joined_typed found closed da dp dq))
  exact out

end Transport

/-! ## the record and its projections -/

/-- a boolean with a proof that it is `False`. -/
def pairs : Family :=
  ⟨[], 0, [⟨[], [⟨[.ordinary true boolType, .ordinary true (.id boolType (.var 0) falsity)],
    .nil⟩]⟩]⟩

/-- the record type. -/
abbrev pairType : Tm := .data 1 0 .nil .nil

/-- the constructor of the record. -/
abbrev pair (b e : Tm) : Tm := .con 1 0 0 .nil (.cons b (.cons e .nil))

/-- the statement of the second field. -/
abbrev isFalse (b : Tm) : Tm := .id boolType b falsity

/-- the first projection of a term. -/
abbrev first (t : Tm) : Tm := .app true (.const 0) t

/-- the type of the first projection. -/
abbrev firstType : Tm := .pi true pairType boolType

/-- the first projection, defined by cases. -/
abbrev firstBody : Tm :=
  .lam true pairType (.elim 1 0 .nil (.cons (.lam true pairType boolType) .nil)
    (.cons (.lam true boolType (.lam true (isFalse (.var 0)) (.var 1))) .nil) .nil (.var 0))

/-- the type of the second projection. -/
abbrev secondType : Tm := .pi true pairType (isFalse (first (.var 0)))

/-- the motive of the second projection. -/
abbrev secondMotive : Tm := .lam true pairType (isFalse (first (.var 0)))

/-- the second projection, defined by cases. -/
abbrev secondBody : Tm :=
  .lam true pairType (.elim 1 0 .nil (.cons secondMotive .nil)
    (.cons (.lam true boolType (.lam true (isFalse (.var 0)) (.var 0))) .nil) .nil (.var 0))

/-- the record needs the booleans. -/
theorem pairs_checked {S : Signature} (found : S.families 0 = some boolFamily) :
    pairs.Checked S := by
  refine .intro (level := fun _ _ => 0) ?_ (fun _ _ _ h => Examples.no_split h)
    (fun _ _ _ => Nat.le_refl _) ?_ ?_
  · simp [Family.Targets, pairs]
  · intro Δ t d
    cases d with
    | index m h => simp [pairs] at m; subst m; exact Examples.no_split h
    | ordinary m c h =>
        simp [pairs] at m; subst m; simp at c; subst c
        rcases DirectExamples.split_two h with ⟨rfl, eq⟩ | ⟨rfl, eq⟩ <;> cases eq
        · exact (boolRules found _).1
        · exact .id (boolRules found _).1 (.var .here) (boolRules found _).2.2
    | domain m c h =>
        simp [pairs] at m; subst m; simp at c; subst c
        rcases DirectExamples.split_two h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq
  · intro Δ N ix d
    cases d with
    | child m c h =>
        simp [pairs] at m; subst m; simp at c; subst c
        rcases DirectExamples.split_two h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq
    | result m c =>
        simp [pairs] at m; subst m; simp at c; subst c
        exact .nil

/-- a signature with the booleans and the record. -/
structure Records (S : Signature) : Prop where
  booleans : S.families 0 = some boolFamily
  records : S.families 1 = some pairs

namespace Records

variable {S : Signature} {Γ : Ctx}

/-- the record type is a type. -/
theorem type (h : Records S) (Γ : Ctx) : Judg S Γ (.typed pairType (.sort 0)) :=
  (pairs_checked h.booleans).form h.records rfl .nil .nil

/-- the statement of the second field is a type. -/
theorem statement (h : Records S) {b : Tm} (db : Judg S Γ (.typed b boolType)) :
    Judg S Γ (.typed (isFalse b) (.sort 0)) :=
  .id (boolRules h.booleans _).1 db (boolRules h.booleans _).2.2

/-- the constructor is typed. -/
theorem record (h : Records S) {b e : Tm} (db : Judg S Γ (.typed b boolType))
    (de : Judg S Γ (.typed e (isFalse b))) : Judg S Γ (.typed (pair b e) pairType) :=
  .con (F := pairs)
    (C := ⟨[.ordinary true boolType, .ordinary true (.id boolType (.var 0) falsity)], .nil⟩) h.records rfl rfl .nil (.cons db (.cons de .nil)) (h.type _)

/-- the constant motive computes. -/
theorem at_bool (h : Records S) {t : Tm} (dt : Judg S Γ (.typed t pairType)) :
    Judg S Γ (.equal (.app true (.lam true pairType boolType) t) boolType (.sort 0)) :=
  .beta (B := .sort 0) (h.type _) .sort (boolRules h.booleans _).1 dt

/-- the method of the first projection. -/
theorem firstMethod (h : Records S) (Γ : Ctx) :
    Judg S Γ (.typed (.lam true boolType (.lam true (isFalse (.var 0)) (.var 1)))
      (.pi true boolType (.pi true (isFalse (.var 0)) boolType))) :=
  .lam (boolRules h.booleans _).1
    (.pi (i := 0) (j := 0) (h.statement (.var .here)) (boolRules h.booleans _).1)
    (.lam (h.statement (.var .here)) (boolRules h.booleans _).1 (.var (.there .here)))

/-- the case of the first projection. -/
theorem firstCase (h : Records S) {t : Tm} (dt : Judg S Γ (.typed t pairType)) :
    Judg S Γ (.typed (.elim 1 0 .nil (.cons (.lam true pairType boolType) .nil)
      (.cons (.lam true boolType (.lam true (isFalse (.var 0)) (.var 1))) .nil) .nil t)
      boolType) := by
  have method : Judg S Γ (.typed (.lam true boolType (.lam true (isFalse (.var 0)) (.var 1)))
      (.pi true boolType (.pi true (isFalse (.var 0))
        (.app true (.lam true pairType boolType) (pair (.var 1) (.var 0)))))) :=
    .conv (h.firstMethod Γ) (.piCong (.reflexive (boolRules h.booleans _).1)
      (.piCong (.reflexive (h.statement (.var .here)))
        (.symm (h.at_bool (h.record (.var (.there .here)) (.var .here))))))
  exact .conv (.elim (F := pairs) (l := 0) (motive := .lam true pairType boolType) h.records rfl rfl
    .nil (.cons (.lam (h.type _) .sort (boolRules h.booleans _).1) .nil) (.cons method .nil) .nil
    dt) (h.at_bool dt)

/-- the first projection is typed. -/
theorem firstTyped (h : Records S) (Γ : Ctx) : Judg S Γ (.typed firstBody firstType) :=
  .lam (h.type _) (boolRules h.booleans _).1 (h.firstCase (.var .here))

/-- the type of the first projection is a type. -/
theorem firstForm (h : Records S) (Γ : Ctx) : Judg S Γ (.typed firstType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.type _) (boolRules h.booleans _).1

/-- the first projection as a constant. -/
theorem firstConst (h : Records S) (found : S.definitions 0 = some (firstType, firstBody))
    (Γ : Ctx) : Judg S Γ (.typed (.const 0) firstType) :=
  .const found (by simp [Tm.Scoped]) (h.firstTyped []).scoped (h.firstForm _) (h.firstTyped _)

/-- **the first projection computes** at a constructor. -/
theorem first_mk (h : Records S) (found : S.definitions 0 = some (firstType, firstBody))
    {b e : Tm} (db : Judg S Γ (.typed b boolType)) (de : Judg S Γ (.typed e (isFalse b))) :
    Judg S Γ (.equal (first (pair b e)) b boolType) := by
  have made := h.record db de
  have unfold : Judg S Γ (.equal (.const 0) firstBody firstType) :=
    .unfold found (by simp [Tm.Scoped]) (h.firstTyped []).scoped (h.firstForm _) (h.firstTyped _)
  have one := Judg.beta (k := true) (B := boolType) (h.type Γ) (boolRules h.booleans _).1
    (h.firstCase (.var .here)) made
  have two : Judg S Γ (.equal
      (.app true (.lam true boolType (.lam true (isFalse (.var 0)) (.var 1))) b)
      (.lam true (isFalse b) b.shift) (.pi true (isFalse b) boolType)) :=
    .beta (B := .pi true (isFalse (.var 0)) boolType) (boolRules h.booleans _).1
      (.pi (i := 0) (j := 0) (h.statement (.var .here)) (boolRules h.booleans _).1)
      (.lam (h.statement (.var .here)) (boolRules h.booleans _).1 (.var (.there .here))) db
  have three := Judg.beta (k := true) (B := boolType) (h.statement db) (boolRules h.booleans _).1
    (db.weaken (isFalse b)) de
  have back : b.shift.inst e = b := by
    rw [Tm.inst, Tm.shift, Tm.subst_rename]; exact Tm.subst_var b
  rw [back] at three
  have applied : Judg S Γ (.typed (.app true (.app true
      (.lam true boolType (.lam true (isFalse (.var 0)) (.var 1))) b) e) boolType) :=
    .app (B := boolType) (.app (B := .pi true (isFalse (.var 0)) boolType) (h.firstMethod Γ) db) de
  refine .trans (.appCong (B := boolType) unfold (.reflexive made)) (.trans one ?_)
  refine .trans (.iota (F := pairs) (p := .nil) (a := .cons b (.cons e .nil))
    (C := ⟨[.ordinary true boolType, .ordinary true (.id boolType (.var 0) falsity)], .nil⟩)
    (method := .lam true boolType (.lam true (isFalse (.var 0)) (.var 1))) h.records rfl rfl rfl
    trivial trivial (h.firstCase made) applied) ?_
  exact .trans (.appCong (B := boolType) two (.reflexive de)) three

/-- the statement about the first projection of a term is a type. -/
theorem claim (h : Records S) (found : S.definitions 0 = some (firstType, firstBody)) {t : Tm}
    (dt : Judg S Γ (.typed t pairType)) : Judg S Γ (.typed (isFalse (first t)) (.sort 0)) :=
  h.statement (.app (B := boolType) (h.firstConst found _) dt)

/-- the motive of the second projection computes. -/
theorem at_claim (h : Records S) (found : S.definitions 0 = some (firstType, firstBody)) {t : Tm}
    (dt : Judg S Γ (.typed t pairType)) :
    Judg S Γ (.equal (.app true secondMotive t) (isFalse (first t)) (.sort 0)) :=
  .beta (B := .sort 0) (h.type _) .sort (h.claim found (.var .here)) dt

/-- the case of the second projection. -/
theorem secondCase (h : Records S) (found : S.definitions 0 = some (firstType, firstBody)) {t : Tm}
    (dt : Judg S Γ (.typed t pairType)) :
    Judg S Γ (.typed (.elim 1 0 .nil (.cons secondMotive .nil)
      (.cons (.lam true boolType (.lam true (isFalse (.var 0)) (.var 0))) .nil) .nil t)
      (isFalse (first t))) := by
  have plain : Judg S Γ (.typed (.lam true boolType (.lam true (isFalse (.var 0)) (.var 0)))
      (.pi true boolType (.pi true (isFalse (.var 0)) (isFalse (.var 1))))) :=
    .lam (boolRules h.booleans _).1
      (.pi (i := 0) (j := 0) (h.statement (.var .here)) (h.statement (.var (.there .here))))
      (.lam (h.statement (.var .here)) (h.statement (.var (.there .here))) (.var .here))
  have made : Judg S (isFalse (.var 0) :: boolType :: Γ)
      (.typed (pair (.var 1) (.var 0)) pairType) := h.record (.var (.there .here)) (.var .here)
  have value := h.first_mk (Γ := isFalse (.var 0) :: boolType :: Γ) found
    (.var (.there .here)) (.var .here)
  have method : Judg S Γ (.typed (.lam true boolType (.lam true (isFalse (.var 0)) (.var 0)))
      (.pi true boolType (.pi true (isFalse (.var 0))
        (.app true secondMotive (pair (.var 1) (.var 0)))))) :=
    .conv plain (.piCong (.reflexive (boolRules h.booleans _).1)
      (.piCong (.reflexive (h.statement (.var .here)))
        (.symm (.trans (h.at_claim found made)
          (.idCong (.reflexive (boolRules h.booleans _).1) value
            (.reflexive (boolRules h.booleans _).2.2))))))
  exact .conv (.elim (F := pairs) (l := 0) (motive := secondMotive) h.records rfl rfl .nil
    (.cons (.lam (h.type _) .sort (h.claim found (.var .here))) .nil) (.cons method .nil) .nil dt)
    (h.at_claim found dt)

/-- the second projection is typed. -/
theorem secondTyped (h : Records S) (found : S.definitions 0 = some (firstType, firstBody))
    (Γ : Ctx) : Judg S Γ (.typed secondBody secondType) :=
  .lam (h.type _) (h.claim found (.var .here)) (h.secondCase found (.var .here))

/-- the type of the second projection is a type. -/
theorem secondForm (h : Records S) (found : S.definitions 0 = some (firstType, firstBody))
    (Γ : Ctx) : Judg S Γ (.typed secondType (.sort 0)) :=
  .pi (i := 0) (j := 0) (h.type _) (h.claim found (.var .here))

end Records

/-! ## the signature -/

/-- the base with the booleans and the record. -/
def base : Base := ⟨⟨signature.family 1 pairs, fun _ => none⟩, fun _ _ => none⟩

/-- the two projections as total definitions. -/
def projections : Stages :=
  [.total 1 secondType secondBody, .total 0 firstType firstBody]

/-- the boolean which is run: the first projection of the partial constant. -/
abbrev probe : Tm := first (.const 2)

/-- the second projection of the partial constant. -/
abbrev proofField : Tm := .app true (.const 1) (.const 2)

/-- the budget of both run facts. -/
abbrev budget : Nat := 20

/-- the number of the inner run fact. -/
abbrev innerNumber : Nat := 7

/-- the table of inner run facts: one fact about the constant of the block. -/
def inner (i : Nat) : Option (Tm × Nat) := if i = innerNumber then some (probe, budget) else none

/-- the witness of the partial constant: a pure record. -/
abbrev witness : Tm := pair falsity (.refl boolType falsity)

/-- the body of the partial constant. its proof field uses the inner run fact. -/
abbrev body : Tm := pair truth (joined probe (.byRun innerNumber) proofField)

/-- the partial block of one constant. -/
def cycle : List Partial := [⟨2, pairType, witness, body⟩]

/-- the prefix with the partial block. -/
def loop : Stages := .partials cycle :: projections

/-- **the signature**: the block and one stratified run fact with the same boolean. -/
def stages : Stages := .fact probe budget :: loop

/-- the closed term of the empty type. it uses only the stratified run fact. -/
def contradiction : Tm :=
  .app true refute (symmetry truth falsity (joined probe (.byRun 3) proofField))

/-- the base is formed. -/
theorem formed : base.Formed where
  pure := .family (.family .empty rfl (bool_checked _)) rfl (pairs_checked rfl)
  booleans := rfl
  tables := fun _ _ _ h => by cases h

/-- the two families in every prefix. -/
theorem records_in (r : Stages) : Records (load base r).sig :=
  ⟨by rw [(load_tables base r).1]; rfl, by rw [(load_tables base r).1]; rfl⟩

section Typing

variable {K : Calculus} {r : Stages} {Γ : Ctx}

/-- the two projections are well-formed in every calculus. -/
theorem projections_formed (K : Calculus) : WellFormed K base projections := by
  have one : WellFormed K base [.total 0 firstType firstBody] := by
    have known := records_in []
    refine .total (.base formed) ⟨rfl, rfl⟩ ⟨⟨0, (known.firstForm []).source rfl⟩,
      (known.firstTyped []).source rfl⟩ ⟨by simp [Erasable], rfl⟩
  have known := records_in [.total 0 firstType firstBody]
  exact .total one ⟨rfl, rfl⟩ ⟨⟨0, (known.secondForm rfl []).source rfl⟩,
    (known.secondTyped rfl []).source rfl⟩ ⟨by simp [Erasable], rfl⟩

/-- a prefix which contains the projections and the block. -/
structure After (r : Stages) : Prop where
  first : (load base r).sig.definitions 0 = some (firstType, firstBody)
  second : (load base r).sig.definitions 1 = some (secondType, secondBody)
  constant : opaques r 2 = some ⟨2, pairType, witness, body⟩

/-- the partial constant is a record. -/
theorem constant_typed (h : After r) (Γ : Ctx) :
    Judge K base r Γ (.typed (.const 2) pairType) :=
  .partialConst (d := ⟨2, pairType, witness, body⟩) h.constant

/-- the probe is a boolean. -/
theorem probe_typed (h : After r) (Γ : Ctx) : Judge K base r Γ (.typed probe boolType) :=
  Judge.app (((records_in r).firstConst h.first Γ).source rfl) (constant_typed h Γ)

/-- the second projection of the constant proves that the probe is `False`. -/
theorem proof_typed (h : After r) (Γ : Ctx) :
    Judge K base r Γ (.typed proofField (isFalse probe)) := by
  have known := records_in r
  have head : Judg (load base r).sig Γ (.typed (.const 1) secondType) :=
    .const h.second (by simp [Tm.Scoped]) (known.secondTyped h.first []).scoped
      (known.secondForm h.first _) (known.secondTyped h.first _)
  exact Judge.app (head.source rfl) (constant_typed h Γ)

/-- the probe is closed. -/
theorem probe_scoped : probe.Scoped 0 := by simp [Tm.Scoped]

/-- **the body of the constant is typed** once the inner run fact is. -/
theorem body_typed (h : After r)
    (fact : Judge K base r Γ (.typed (.byRun innerNumber) (.id boolType probe truth))) :
    Judge K base r Γ (.typed body pairType) := by
  have known := records_in r
  have proof := joined_typed (K := K) known.booleans probe_scoped (probe_typed h) fact
    (proof_typed h Γ)
  exact .con (F := pairs)
    (C := ⟨[.ordinary true boolType, .ordinary true (.id boolType (.var 0) falsity)], .nil⟩)
    known.records rfl rfl .nil (.cons (sourceBool known.booleans _).2.1 (.cons proof .nil))
    ((known.type Γ).source rfl)

/-- **the closed term of the empty type** is typed in every calculus which has the stratified run
fact after the block. -/
theorem contradiction_typed (h : After r)
    (fact : Judge K base r [] (.typed (.byRun 3) (.id boolType probe truth))) :
    Judge K base r [] (.typed contradiction .void) :=
  absurd_typed (records_in r).booleans probe_scoped (probe_typed h) fact (proof_typed h [])

end Typing

/-- the block with its projections. -/
theorem loop_after : After loop := ⟨rfl, rfl, rfl⟩

/-- the signature after the run fact. -/
theorem stages_after : After stages := ⟨rfl, rfl, rfl⟩

/-- **the run of the probe succeeds**: it unfolds the constant once and returns `True`. -/
theorem probe_runs (inner : Nat → Option (Tm × Nat)) :
    ∃ steps, Succeeds (relaxed inner) base loop probe budget steps 1 := by
  have computed : eval (machine base loop) 30 .nil
      (.app (.glob (totalName 0)) (.glob (.part 2))) = some (trueValue, 11, 1) := rfl
  exact ⟨_, _, rfl, eval_sound _ _ _ _ _ _ _ computed, by decide⟩

/-- the inner run fact is accepted by the weaker rule. -/
theorem inner_fact (Γ : Ctx) :
    Judge (relaxed inner) base loop Γ
      (.typed (.byRun innerNumber) (.id boolType probe truth)) := by
  obtain ⟨_, e, code, run, small⟩ := probe_runs inner
  exact .byRun (.inr ⟨⟨_, _, rfl⟩, rfl, by decide, rfl⟩) (probe_typed loop_after _) probe_scoped
    code run small

/-- the block is well-formed in the weaker calculus. -/
theorem loop_formed : WellFormed (relaxed inner) base loop := by
  have known := records_in projections
  refine .partials (projections_formed _) (by simp [cycle]) ?_ ?_ ?_ ?_ <;> intro d m <;>
    simp only [cycle, List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, rfl⟩
  · obtain ⟨bool, _, no⟩ := boolRules known.booleans []
    exact ⟨⟨0, (known.type []).source rfl⟩, (known.record no (.refl bool no)).source rfl⟩
  · exact body_typed loop_after (inner_fact _)
  · exact ⟨⟨by simp [Erasable], rfl⟩, ⟨by simp [Erasable], rfl⟩⟩

/-- the whole signature is well-formed in the weaker calculus. -/
theorem stages_formed : WellFormed (relaxed inner) base stages := by
  obtain ⟨_, success⟩ := probe_runs inner
  exact .fact loop_formed (probe_typed loop_after _) probe_scoped (by simp [Erasable]) success

/-- after the last run fact the weaker calculus has only stratified run facts. -/
theorem stages_scope {i : Nat} {earlier : Stages} {b : Tm} {n : Nat}
    (h : cyclicScope inner stages i earlier b n) : HasFact stages i earlier b n := by
  rcases h with h | ⟨⟨_, _, no⟩, _⟩
  · exact h
  · cases no

/-- **cyclic run facts are inconsistent.** when a run fact in the body of a partial block may depend
on that block, there is a well-formed signature, each of whose run facts is given by a successful
run, with a closed term of the empty type. -/
theorem cyclic_inconsistent :
    WellFormed (relaxed inner) base stages ∧
      (∃ steps, Succeeds (relaxed inner) base loop probe budget steps 1) ∧
      Judge (relaxed inner) base stages [] (.typed contradiction .void) := by
  refine ⟨stages_formed, probe_runs inner, contradiction_typed stages_after ?_⟩
  obtain ⟨_, e, code, run, small⟩ := probe_runs inner
  exact .byRun (.inl .here) (probe_typed loop_after _) probe_scoped code run small

/-- **stratification excludes the signature**: it is not well-formed in the calculus of the
paper. -/
theorem not_stratified : ¬ WellFormed strict base stages := by
  intro wf
  refine consistent wf contradiction (contradiction_typed stages_after ?_)
  obtain ⟨_, e, code, run, small⟩ := probe_runs inner
  exact .byRun .here (probe_typed loop_after _) probe_scoped code run small

/-! ## the other orientation of the transport -/

/-- the body whose transport keeps the second projection of the constant. -/
abbrev keptBody : Tm :=
  pair truth (transport probe (fun z => .id boolType z falsity) proofField truth
    (.byRun innerNumber))

/-- the prefix with that body. -/
def keptLoop : Stages := .partials [⟨2, pairType, witness, keptBody⟩] :: projections

/-- **the run of the other orientation diverges**: the constant has no successful run of any length,
because its proof field evaluates the constant again. so the weaker rule rejects this block. -/
theorem kept_diverges (env : Val) (steps unfoldings : Nat) (value : Val) :
    ¬ Eval (machine base keptLoop) env (.glob (.part 2)) steps unfoldings value := by
  induction steps using Nat.strongRecOn generalizing env unfoldings value with
  | ind steps shorter =>
    intro ran
    cases ran with
    | glob found ranBody =>
      have code : (machine base keptLoop).globals (.part 2) = some (.con (tag 1 0 0)
          (.pair (.con (tag 0 0 1) .nil)
            (.pair (.jay (.app (.glob (totalName 1)) (.glob (.part 2)))) .nil))) := rfl
      rw [code] at found
      cases found
      cases ranBody with
      | con ranFields =>
        cases ranFields with
        | pair _ ranProof =>
          cases ranProof with
          | pair ranTransport _ =>
            cases ranTransport with
            | jay ranBase =>
              cases ranBase with
              | app _ ranArgument _ => exact shorter _ (by omega) _ _ _ ranArgument

/-- the probe of that block does not run, so no run fact about it exists. -/
theorem kept_rejected (inner : Nat → Option (Tm × Nat)) (budget steps unfoldings : Nat) :
    ¬ Succeeds (relaxed inner) base keptLoop probe budget steps unfoldings := by
  rintro ⟨e, code, run, _⟩
  have same : sourceCode base keptLoop probe =
      some (.app (.glob (totalName 0)) (.glob (.part 2))) := rfl
  rw [same] at code
  cases code
  cases run with
  | app _ ranArgument _ => exact kept_diverges _ _ _ _ ranArgument

/-- **only the check of the body uses the relaxation.** every other check of the example is made in
the calculus of the paper, so a relaxation for bodies alone is already inconsistent. -/
theorem only_the_body :
    WellFormed strict base projections ∧
    Checked strict base projections pairType witness ∧
    Runnable base projections witness ∧ Runnable base loop body ∧
    Judge (relaxed inner) base loop [] (.typed body pairType) ∧
    Judge strict base loop [] (.typed probe boolType) ∧
    (∃ steps, Succeeds strict base loop probe budget steps 1) ∧
    Judge strict base stages [] (.typed contradiction .void) := by
  have known := records_in projections
  obtain ⟨bool, _, no⟩ := boolRules known.booleans []
  have runs : ∃ steps, Succeeds strict base loop probe budget steps 1 := probe_runs inner
  refine ⟨projections_formed _, ⟨⟨0, (known.type []).source rfl⟩,
    (known.record no (.refl bool no)).source rfl⟩, ⟨by simp [Erasable], rfl⟩,
    ⟨by simp [Erasable], rfl⟩, body_typed loop_after (inner_fact _), probe_typed loop_after _,
    runs, contradiction_typed stages_after ?_⟩
  obtain ⟨_, e, code, run, small⟩ := runs
  exact .byRun .here (probe_typed loop_after _) probe_scoped code run small

/-- the scope of the relaxed calculus is wider than the sentence of the paper: a total definition right
after the block may use the inner fact too. the example does not use this. -/
theorem wider : WellFormed (relaxed inner) base
    (.total 9 (.id boolType probe truth) (.byRun innerNumber) :: loop) := by
  have bool := fun Γ => (boolRules (records_in loop).booleans Γ).1.source (K := relaxed inner)
    (B := base) (r := loop) rfl
  have yes := fun Γ => (boolRules (records_in loop).booleans Γ).2.1.source (K := relaxed inner)
    (B := base) (r := loop) rfl
  exact .total loop_formed ⟨rfl, rfl⟩ ⟨⟨0, .id (bool _) (probe_typed loop_after _) (yes _)⟩,
    inner_fact _⟩ ⟨by simp [Erasable], rfl⟩

/-- in the calculus of the paper the body is not typed, whatever number the inner fact has. -/
theorem body_not_strict (i : Nat) (T : Tm) :
    ¬ Judge strict base loop [] (.typed (pair truth (joined probe (.byRun i) proofField)) T) := by
  intro d
  have u := d.uses
  simp only [Tm.Uses] at u
  have : InScope strict loop i := by grind
  obtain ⟨_, _, _, s⟩ := this
  cases s with | there s => cases s with | there s => cases s with | there s => cases s

/-- a run proof with a recorded successful run. -/
def Ran (K : Calculus) (B : Base) (r : Stages) (i : Nat) : Prop :=
  ∃ earlier b n e s u, K.scope r i earlier b n ∧ sourceCode B earlier b = some e ∧
    K.run (machine B earlier) e s u trueValue ∧ s ≤ n

/-- every run proof of a typed term has a recorded successful run. -/
theorem ran {K : Calculus} {B : Base} {r : Stages} {Γ : Ctx} {J : Form} (d : Judge K B r Γ J) :
    Named (Known B r) (Ran K B r) J := by
  induction d <;> simp only [Named, Tm.Uses, Tm.IsSpine] at *
  case const found _ _ _ _ _ _ => exact .inl (by rw [found]; rfl)
  case partialConst found => exact .inr (by rw [found]; rfl)
  case byRun scope _ _ code run small _ => exact ⟨_, _, _, _, _, _, scope, code, run, small⟩
  case litCase branches _ _ _ _ p bs d s =>
    obtain ⟨n, hn⟩ := Tm.fresh _
    exact ⟨p, branches.uses bs, d n (hn n (Nat.le_refl _)), s⟩
  case call fits _ ih =>
    obtain ⟨name, arguments⟩ := Tm.Uses.apps_parts fits.isSpine ih
    exact ⟨name, fits.isSpine, arguments⟩
  all_goals grind

/-- **the relaxed calculus rejects the block with the other orientation.** -/
theorem kept_not_formed : ¬ WellFormed (relaxed inner) base keptLoop := by
  intro wf
  cases wf with
  | partials _ _ _ _ bodies _ =>
    have u : keptBody.Uses (Known base keptLoop) (Ran (relaxed inner) base keptLoop) :=
      ran (bodies _ (List.mem_singleton.mpr rfl))
    simp only [Tm.Uses] at u
    have : Ran (relaxed inner) base keptLoop innerNumber := by grind
    obtain ⟨earlier, b, n, e, s, v, scope, code, run, small⟩ := this
    rcases scope with h | ⟨_, rfl, _, h⟩
    · cases h with | there h => cases h with | there h => cases h with | there h => cases h
    · cases h
      exact kept_rejected inner budget s v ⟨e, code, run, small⟩

end LambdaP.Full.Stages.Cyclic
