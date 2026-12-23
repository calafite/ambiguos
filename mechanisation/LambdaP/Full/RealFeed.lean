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
  | skip {A B t x slot slots T y} : (∀ n, slot n = none) → Typed S x A →
      Feed S R env (B.inst x) (.app false t x) slots T y →
      Feed S R env (.pi false A B) t (slot :: slots) T y

variable {S : Signature} {R : Runtime} {env v : Val} {A t B u C z : Tm}
  {slots more : List Slot} {e : Expr}

/-- the resulting application is well typed. -/
theorem Feed.typed (h : Feed S R env A t slots B u) (ty : Typed S t A) : Typed S u B := by
  induction h with
  | done => exact ty
  | step arg _ _ _ ih => exact ih (.app ty arg)
  | skip _ arg _ ih => exact ih (.app ty arg)

/-- concatenate the field applications and the hypothesis applications. -/
theorem Feed.append (h : Feed S R env A t slots B u) (rest : Feed S R env B u more C z) :
    Feed S R env A t (slots ++ more) C z := by
  induction h with
  | done => exact rest
  | step arg slot code _ ih => exact .step arg slot code (ih rest)
  | skip none arg _ ih => exact .skip none arg (ih rest)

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
  | @skip A B t x slot slots T y none arg tail ih =>
    rw [List.filterMap_cons, none 0] at run
    exact ih (.app ty arg) (fun _ _ _ ev =>
      (fn _ _ _ ev).skip (Interprets.term model ty) (Interprets.term model arg)) run

/-- whether a slot supplies code at depth zero. an omitted binder has no code. -/
def Slot.mark (slot : Slot) : Bool := (slot 0).isSome

/-- the slots of the field binders of a method, in constructor order: a retained field is read
at its position in the runtime tuple, an omitted field has no code. -/
def keptSlots (start : Nat) : List Arg → List Slot
  | [] => []
  | a :: rest =>
    cond a.kept (fun depth => some (Expr.var (start + depth))) (fun _ => none) ::
      keptSlots (cond a.kept (start + 1) start) rest

/-- the slots of the recursion hypotheses of a direct constructor. `start` is the position of
the next retained field in the runtime tuple. -/
def reqSlots (names : Nat → Name) (fixed fields : Nat) : Nat → List Arg → List Slot
  | _, [] => []
  | start, .ordinary k _ :: rest => reqSlots names fixed fields (cond k (start + 1) start) rest
  | start, .recursive k _ j _ :: rest =>
    cond k (fun depth => some (childCall names fixed fields start j 0 depth)) (fun _ => none) ::
      reqSlots names fixed fields (cond k (start + 1) start) rest

variable {args : List Arg} {names : Nat → Name} {fixed fields : Nat}

/-- the retained fields of a constructor with one more argument. -/
theorem retained_snoc (pre : List Arg) (a : Arg) :
    retained (pre ++ [a]) = retained pre + if a.kept then 1 else 0 := by
  unfold retained
  rw [List.filter_append]
  cases h : a.kept <;> simp [h]

/-- the retained fields of a constructor with a leading argument. -/
theorem retained_cons (a : Arg) (rest : List Arg) :
    retained (a :: rest) = (if a.kept then 1 else 0) + retained rest := by
  unfold retained
  cases h : a.kept <;> simp [h, Nat.add_comm]

/-- field slots of any constructor are the slots of the retained fields in tuple order. -/
theorem fieldSlots_keptSlots (args : List Arg) : fieldSlots args = keptSlots 0 args := by
  suffices ∀ pre rest : List Arg,
      ((rest.zipIdx pre.length).map fun (a, i) n =>
        if a.kept then some (Expr.var (retained ((pre ++ rest).take i) + n)) else none) =
        keptSlots (retained pre) rest by simpa [fieldSlots, retained] using this [] args
  intro pre rest
  induction rest generalizing pre with
  | nil => rfl
  | cons a rest ih =>
    have take : (pre ++ a :: rest).take pre.length = pre := by simp
    have next := ih (pre ++ [a])
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
      retained_snoc] at next
    simp only [List.zipIdx_cons, List.map_cons, take, keptSlots]
    rw [next]
    cases h : a.kept <;> simp

/-- slots of the retained fields read the variables in order. -/
theorem keptSlots_zero (start : Nat) (args : List Arg) :
    (keptSlots start args).filterMap (· 0) = (List.range' start (retained args)).map Expr.var := by
  induction args generalizing start with
  | nil => rfl
  | cons a rest ih =>
    rw [retained_cons]
    cases h : a.kept
    · simp only [keptSlots, h, Bool.cond_false, List.filterMap_cons, Nat.zero_add, Bool.false_eq_true,
        ↓reduceIte]
      exact ih start
    · simp only [keptSlots, h, Bool.cond_true, List.filterMap_cons, Nat.add_comm 1, Nat.add_zero,
        List.range'_succ, List.map_cons, ↓reduceIte]
      rw [ih]

/-- the marks of the field slots are the marks of the arguments. -/
theorem keptSlots_marks (start : Nat) (args : List Arg) :
    (keptSlots start args).map Slot.mark = args.map Arg.kept := by
  induction args generalizing start with
  | nil => rfl
  | cons a rest ih =>
    cases h : a.kept <;> simp [keptSlots, Slot.mark, h, ih]

/-- generated calls for a direct constructor read the runtime position of each retained child. -/
theorem calls_reqSlots (all : ∀ a ∈ args, a.Shallow) :
    calls names fixed args = reqSlots names fixed (retained args) 0 args := by
  unfold calls
  suffices ∀ (pre rest : List Arg) (flags : List Bool), (∀ a ∈ rest, a.Shallow) →
      (recursives flags pre.length rest).map (fun (pos, _, k, ds, j, _) depth =>
        if k then some (childCall names fixed (retained (pre ++ rest)) (retained ((pre ++ rest).take pos))
          j (ds.filter Prod.fst).length depth) else none) =
        reqSlots names fixed (retained (pre ++ rest)) (retained pre) rest by
    exact this [] args [] all
  intro pre rest
  induction rest generalizing pre with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro flags h
    have direct := h a (by simp)
    have next := ih (pre ++ [a]) (a.isOrdinary :: flags)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
      retained_snoc] at next
    cases a with
    | ordinary k t =>
      cases k <;> simpa [reqSlots, recursives, Arg.kept, Arg.isOrdinary] using next
    | recursive k ds j ix =>
      obtain ⟨rfl, rfl⟩ := direct
      have take : (pre ++ Arg.recursive k [] j Tm.nil :: rest).take pre.length = pre := by simp
      simp only [Arg.isOrdinary, Arg.kept] at next
      simp only [recursives, List.map_cons, take, reqSlots, List.filter_nil, List.length_nil]
      cases k <;> simp_all

/-- the marks of the hypothesis slots are the marks of the recursive fields. -/
theorem reqSlots_marks (start : Nat) (args : List Arg) :
    (reqSlots names fixed fields start args).map Slot.mark =
      (recursives flags pos args).map (fun r => r.2.2.1) := by
  induction args generalizing start flags pos with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | ordinary k t => simpa [reqSlots, recursives] using ih _
    | recursive k ds j ix =>
      cases k <;> simp [reqSlots, recursives, Slot.mark] <;> exact ih _

end LambdaP.Full
