/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RuntimeBranches

/-!
# method applications with code for arguments
-/

namespace LambdaP.Full

/-- code for an argument, shifted under later binders. -/
abbrev Slot := Nat → Option Expr

/-- a slot supplies an argument in every fresh extension. -/
def Offers (S : Signature) (R : Runtime) (env : Val) (A x : Tm) (slot : Slot) : Prop :=
  ∀ {n tail e}, Extra env n tail → slot n = some e → Realises R tail e (Real S R A x)

/-- a sequence of dependent applications with a slot for every argument. -/
inductive Feed (S : Signature) (R : Runtime) (env : Val) :
    Tm → Tm → List Slot → Tm → Tm → Prop where
  | done {T t} : Feed S R env T t [] T t
  | step {A B t x slot slots T y} : Typed S x A → Offers S R env A x slot →
      (slot 0).isSome = true →
      Feed S R env (B.inst x) (.app true t x) slots T y →
      Feed S R env (.pi true A B) t (slot :: slots) T y

variable {S : Signature} {R : Runtime} {env v : Val} {A t B u C z : Tm}
  {slots more : List Slot} {e : Expr}

/-- the resulting application is well typed. -/
theorem Feed.typed (h : Feed S R env A t slots B u) (ty : Typed S t A) : Typed S u B := by
  induction h with
  | done => exact ty
  | step arg _ _ _ ih => exact ih (.app ty arg)

/-- concatenate the field applications and the hypothesis applications. -/
theorem Feed.append (h : Feed S R env A t slots B u) (rest : Feed S R env B u more C z) :
    Feed S R env A t (slots ++ more) C z := by
  induction h with
  | done => exact rest
  | step arg slot code _ ih => exact .step arg slot code (ih rest)

/-- evaluating an ordinary method call uses the supplied slots at depth zero. -/
theorem Feed.run (h : Feed S R env A t slots B u) (model : Interprets S S R)
    (ty : Typed S t A) (fn : Realises R env e (Real S R A t))
    (run : RunsTo R env ((slots.filterMap (· 0)).foldl Expr.app e) v) : Real S R B u v := by
  induction h generalizing e with
  | done => exact run.real fn
  | @step A B t x slot slots T y arg offer code tail ih =>
    obtain ⟨a, g⟩ := Option.isSome_iff_exists.mp code
    rw [List.filterMap_cons, g] at run
    apply ih (e := .app e a) (.app ty arg) _ run
    intro _ _ _ ev
    cases ev with
    | app df da db =>
      exact (fn _ _ _ df).apply (Interprets.term model ty) (Interprets.term model arg)
        (offer .nil g _ _ _ da) _ _ _ db

/-- the direct slots for a consecutive sequence of retained fields. -/
def positions (start : Nat) : Nat → List Slot
  | 0 => []
  | n+1 => (fun depth => some (.var (start + depth))) :: positions (start+1) n

/-- slots for recursive calls in a list of plain fields. -/
def requests (names : Nat → Name) (fixed fields start : Nat) : List Arg → List Slot
  | [] => []
  | .ordinary _ _ :: rest => requests names fixed fields (start+1) rest
  | .recursive _ _ j _ :: rest =>
    (fun n => some (childCall names fixed fields start j 0 n)) ::
      requests names fixed fields (start+1) rest

variable {args : List Arg} {names : Nat → Name} {fixed fields : Nat}

/-- all the fields of a plain constructor survive erasure. -/
theorem retained_plain (all : ∀ a ∈ args, a.Plain) : retained args = args.length := by
  unfold retained
  rw [List.filter_eq_self.mpr (fun a h => (all a h).kept)]

/-- the number of retained fields before any position in the constructor. -/
theorem retained_take (all : ∀ a ∈ args, a.Plain) (i : Nat) (hi : i ≤ args.length) :
    retained (args.take i) = i := by
  rw [retained_plain (fun a h => all a (List.mem_of_mem_take h)), List.length_take,
    Nat.min_eq_left hi]

/-- generated calls for a plain constructor are direct recursive calls. -/
theorem calls_plain (all : ∀ a ∈ args, a.Plain) :
    calls names fixed args = requests names fixed args.length 0 args := by
  unfold calls
  rw [retained_plain all]
  suffices ∀ (rest : List Arg) (start : Nat) (flags : List Bool),
      (∀ a ∈ rest, a.Plain) → start + rest.length ≤ args.length →
      (recursives flags start rest).map (fun (pos, _, k, ds, j, _) depth =>
        if k then some (childCall names fixed args.length (retained (args.take pos)) j
          (ds.filter Prod.fst).length depth) else none) =
        requests names fixed args.length start rest from this args 0 [] all (by simp)
  intro rest
  induction rest with
  | nil => intro _ _ _ _; rfl
  | cons a rest ih =>
    intro start flags h len
    rw [List.length_cons] at len
    have plain := h a (by simp)
    have next := ih (start+1) (a.isOrdinary :: flags)
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
    cases a with
    | ordinary => exact next
    | recursive k ds j ix =>
      obtain ⟨rfl, rfl, rfl⟩ := plain
      rw [recursives, List.map_cons, requests]
      simp only [retained_take all start (by omega)]
      exact congrArg (List.cons _) next

/-- field slots of a plain constructor follow tuple order. -/
theorem fieldSlots_plain (all : ∀ a ∈ args, a.Plain) :
    fieldSlots args = positions 0 args.length := by
  suffices ∀ (rest : List Arg) (start : Nat), (∀ a ∈ rest, a.Plain) →
      start + rest.length ≤ args.length →
      (rest.zipIdx start).map (fun (a, i) n =>
        if a.kept then some (Expr.var (retained (args.take i) + n)) else none) =
        positions start rest.length from this args 0 all (by simp)
  intro rest
  induction rest with
  | nil => intro _ _ _; rfl
  | cons a rest ih =>
    intro start h len
    rw [List.length_cons] at len
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, positions,
      (h a (by simp)).kept, retained_take all start (by omega), ↓reduceIte]
    rw [ih (start+1) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)]

/-- reading all field slots at the branch root gives the generated variables. -/
theorem positions_zero (n : Nat) :
    (positions 0 n).filterMap (· 0) = (List.range n).map Expr.var := by
  suffices ∀ start, (positions start n).filterMap (· 0) =
      (List.range' start n).map Expr.var by simpa only [List.range_eq_range'] using this 0
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro start
    simp only [positions, List.filterMap_cons, List.range'_succ, List.map_cons, Nat.add_zero]
    rw [ih]

end LambdaP.Full
