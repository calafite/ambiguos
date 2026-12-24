/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.RealClauses

/-!
# inverting the generated calls
-/

namespace LambdaP.Full

/-- a successful run with the two counters hidden. -/
def RunsTo (R : Runtime) (env : Val) (e : Expr) (v : Val) : Prop :=
  ∃ s u, Eval R env e s u v

/-- evaluation of an expression followed by applications to the given values. -/
inductive Invoke (R : Runtime) : Val → Expr → List Val → Val → Prop where
  | done {env e v} : RunsTo R env e v → Invoke R env e [] v
  | more {env e closed body w ws v} : RunsTo R env e (.clos closed body) →
      Invoke R (.pair w closed) body ws v → Invoke R env e (w :: ws) v

/-- evaluation of all the arguments, in source order. -/
inductive Many (R : Runtime) (env : Val) : List Expr → List Val → Prop where
  | nil : Many R env [] []
  | cons {e es w ws} : RunsTo R env e w → Many R env es ws → Many R env (e :: es) (w :: ws)

/-- a tuple in constructor order. -/
def pack (ws : List Val) : Val := ws.foldr Val.pair .nil

/-- the environment of a sequence of abstractions, newest value first. -/
def pushAll (env : Val) (ws : List Val) : Val := ws.foldl (fun e w => .pair w e) env

variable {R : Runtime} {env v w : Val} {e f a : Expr} {es : List Expr} {ws vs : List Val}

/-- use a successful run in a realisation test. -/
theorem RunsTo.real {test} (ev : RunsTo R env e v) (h : Realises R env e test) : test v := by
  obtain ⟨_, _, run⟩ := ev
  exact h _ _ _ run

/-- identify both the result of running a function and the remaining call. -/
theorem Invoke.split (h : Invoke R env e ws v) :
    ∃ z, RunsTo R env e z ∧
      match ws with
      | [] => z = v
      | w :: rest => ∃ closed body, z = .clos closed body ∧ Invoke R (.pair w closed) body rest v := by
  cases h with
  | done run => exact ⟨_, run, rfl⟩
  | more run tail => exact ⟨_, run, _, _, rfl, tail⟩

/-- run a function with one explicit expression before the remaining values. -/
theorem Invoke.app (h : Invoke R env (.app f a) ws v) :
    ∃ w, RunsTo R env a w ∧ Invoke R env f (w :: ws) v := by
  cases h with
  | done run =>
    obtain ⟨_, _, ev⟩ := run
    cases ev with
    | app df da db => exact ⟨_, ⟨_, _, da⟩, .more ⟨_, _, df⟩ (.done ⟨_, _, db⟩)⟩
  | more run more =>
    obtain ⟨_, _, ev⟩ := run
    cases ev with
    | app df da db => exact ⟨_, ⟨_, _, da⟩, .more ⟨_, _, df⟩ (.more ⟨_, _, db⟩ more)⟩

/-- split off the explicit arguments of a generated left associated application. -/
theorem Invoke.apps (h : Invoke R env (es.foldl Expr.app f) ws v) :
    ∃ vs, Many R env es vs ∧ Invoke R env f (vs ++ ws) v := by
  induction es generalizing f with
  | nil => exact ⟨[], .nil, h⟩
  | cons e es ih =>
    obtain ⟨xs, runs, more⟩ := ih (f := .app f e) h
    obtain ⟨x, run, prev⟩ := more.app
    exact ⟨x :: xs, .cons run runs, prev⟩

/-- a global starts its body in the empty environment. -/
theorem Invoke.global {g} (h : Invoke R env (.glob g) ws v) (body : R.globals g = some e) :
    Invoke R .nil e ws v := by
  cases h with
  | done run =>
    obtain ⟨_, _, ev⟩ := run
    cases ev with
    | glob found r => rw [body] at found; cases found; exact .done ⟨_, _, r⟩
  | more run more =>
    obtain ⟨_, _, ev⟩ := run
    cases ev with
    | glob found r => rw [body] at found; cases found; exact .more ⟨_, _, r⟩ more

/-- after one value per binder the body runs in the extended environment. -/
theorem Invoke.binders {n} (h : Invoke R env (abstractions n e) ws v) (size : n = ws.length) :
    RunsTo R (pushAll env ws) e v := by
  subst n
  induction ws generalizing env with
  | nil => cases h with | done run => exact run
  | cons w ws ih =>
    cases h with
    | more run next =>
      obtain ⟨_, _, ev⟩ := run
      cases ev
      exact ih next

/-- reconstruct a sequence of applications from a run of the body. -/
theorem RunsTo.binders (h : RunsTo R (pushAll env ws) e v) :
    Invoke R env (abstractions ws.length e) ws v := by
  induction ws generalizing env with
  | nil => exact .done h
  | cons w ws ih => exact .more ⟨_, _, .lam⟩ (ih (env := .pair w env) h)

/-- replace a closed body by a call to its global name. -/
theorem Invoke.name {g} (h : Invoke R .nil e ws v) (found : R.globals g = some e) :
    Invoke R env (.glob g) ws v := by
  cases h with
  | done run =>
    obtain ⟨_, _, d⟩ := run
    exact .done ⟨_, _, .glob found d⟩
  | more run next =>
    obtain ⟨_, _, d⟩ := run
    exact .more ⟨_, _, .glob found d⟩ next

/-- each generated argument has one result. -/
theorem Many.length (h : Many R env es ws) : ws.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- lookup after a sequence of applications, in reverse binding order. -/
theorem pushAll_look {i} (h : ws[i]? = some w) (env : Val) :
    (pushAll env ws).look (ws.length - 1 - i) = some w := by
  induction ws generalizing i env with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases h
      suffices ∀ (vs : List Val) (u : Val), (pushAll u vs).look vs.length = u.look 0 from
        this xs (.pair w env)
      intro vs u
      have aux : ∀ (vs : List Val) (u : Val) (i : Nat),
          (pushAll u vs).look (i + vs.length) = u.look i := by
        intro ys
        induction ys with
        | nil => intro _ _; rfl
        | cons y ys step =>
          intro u i
          rw [List.length_cons, show i + (ys.length + 1) = (i + 1) + ys.length by omega]
          exact step (.pair y u) (i + 1)
      simpa using aux vs u 0
    | succ i =>
      rw [List.length_cons, show xs.length + 1 - 1 - (i + 1) = xs.length - 1 - i by omega]
      exact ih h (.pair x env)

/-- constructor tuples extend an environment in field order. -/
theorem pack_extend (ws : List Val) (env : Val) : (pack ws).extend env = ws.foldr Val.pair env := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact congrArg (Val.pair w) ih

/-- a tuple lookup agrees with list indexing. -/
theorem pack_look (ws : List Val) (i : Nat) : (pack ws).look i = ws[i]? := by
  induction ws generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i

end LambdaP.Full
