/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-24
-/

/-!
# the erased language of λP and its strict, step-counted evaluation

everything that could be a list (environments, constructor fields, branch
tables, argument tuples) is encoded with binary formers inside `Val` or
`Expr`. this keeps every judgement a single inductive type, so each proof
is one induction on a derivation.
-/

namespace LambdaP

/-- global names: total definitions, partial constants, and the auxiliary
globals which present one partial constant at a fixed unrolling depth. -/
inductive Name where
  | total (index : Nat)
  | part (index : Nat)
  | aux (index : Nat) (depth : Nat)
  deriving DecidableEq, Repr

/-- the erased syntax. `alt` and `dflt` and `noalt` form a branch table,
`nil` and `pair` form a tuple of constructor fields or arguments. -/
inductive Expr where
  | var (index : Nat)
  | glob (name : Name)
  | lam (body : Expr)
  | app (function argument : Expr)
  | letE (bound body : Expr)
  | nil
  | pair (head tail : Expr)
  | con (tag : Nat) (fields : Expr)
  | case (scrutinee table : Expr)
  | alt (tag : Nat) (branch rest : Expr)
  | dflt (branch : Expr)
  | noalt
  | lit (value : Nat)
  | jay (base : Expr)
  | unit
  | prim (operation : Nat) (arguments : Expr)
  | hprim (operation : Nat) (arguments : Expr)
  | trap
  deriving DecidableEq, Repr

/-- runtime values. environments are tuples built from `nil` and `pair`. -/
inductive Val where
  | clos (env : Val) (body : Expr)
  | con (tag : Nat) (fields : Val)
  | nil
  | pair (head tail : Val)
  | lit (value : Nat)
  | erased
  deriving DecidableEq, Repr

/-- reads a variable from an environment tuple. -/
def Val.look : Val → Nat → Option Val
  | .pair head _, 0 => some head
  | .pair _ tail, index + 1 => tail.look index
  | _, _ => none

/-- puts a tuple of fields in front of an environment. -/
def Val.extend : Val → Val → Val
  | .pair head tail, env => .pair head (tail.extend env)
  | _, env => env

/-- binds the members of a tuple in order, so the last one is the newest variable. -/
def Val.bindAll : Val → Val → Val
  | .pair head tail, env => tail.bindAll (.pair head env)
  | _, env => env

/-- selects the branch for a tag, falling back to a default branch. -/
def Expr.select : Expr → Nat → Option Expr
  | .alt tag branch rest, wanted => if tag = wanted then some branch else rest.select wanted
  | .dflt branch, _ => some branch
  | _, _ => none

/-- values built only from constructors, literals and the placeholder. -/
inductive Ground : Val → Prop where
  | lit (value) : Ground (.lit value)
  | erased : Ground .erased
  | nil : Ground .nil
  | pair {head tail} : Ground head → Ground tail → Ground (.pair head tail)
  | con {tag fields} : Ground fields → Ground (.con tag fields)

/-- only references to partial constants count as partial unfoldings. -/
def Name.weight : Name → Nat
  | .part _ => 1
  | _ => 0

/-- a runtime environment: global bodies, tables of the atomic primitives, and the fixed bodies of
the higher-order primitives, which read their arguments as variables. -/
structure Runtime where
  globals : Name → Option Expr
  delta : Nat → Val → Option Val
  higher : Nat → Expr

/-- `Eval run env expr steps unfoldings value` is a successful strict run. -/
inductive Eval (run : Runtime) : Val → Expr → Nat → Nat → Val → Prop where
  | var {env index value} :
      env.look index = some value → Eval run env (.var index) 0 0 value
  | lam {env body} : Eval run env (.lam body) 0 0 (.clos env body)
  | lit {env value} : Eval run env (.lit value) 0 0 (.lit value)
  | unit {env} : Eval run env .unit 0 0 .erased
  | nil {env} : Eval run env .nil 0 0 .nil
  | pair {env head tail s₁ u₁ v₁ s₂ u₂ v₂} :
      Eval run env head s₁ u₁ v₁ → Eval run env tail s₂ u₂ v₂ →
      Eval run env (.pair head tail) (s₁ + s₂) (u₁ + u₂) (.pair v₁ v₂)
  | con {env tag fields s u v} :
      Eval run env fields s u v → Eval run env (.con tag fields) s u (.con tag v)
  | glob {env name body s u v} :
      run.globals name = some body → Eval run .nil body s u v →
      Eval run env (.glob name) (s + 1) (u + name.weight) v
  | app {env function argument closed body s₁ u₁ s₂ u₂ w s₃ u₃ v} :
      Eval run env function s₁ u₁ (.clos closed body) →
      Eval run env argument s₂ u₂ w →
      Eval run (.pair w closed) body s₃ u₃ v →
      Eval run env (.app function argument) (s₁ + s₂ + s₃ + 1) (u₁ + u₂ + u₃) v
  | letE {env bound body s₁ u₁ w s₂ u₂ v} :
      Eval run env bound s₁ u₁ w → Eval run (.pair w env) body s₂ u₂ v →
      Eval run env (.letE bound body) (s₁ + s₂) (u₁ + u₂) v
  | caseCon {env scrutinee table tag fields branch s₁ u₁ s₂ u₂ v} :
      Eval run env scrutinee s₁ u₁ (.con tag fields) →
      table.select tag = some branch →
      Eval run (fields.extend env) branch s₂ u₂ v →
      Eval run env (.case scrutinee table) (s₁ + s₂ + 1) (u₁ + u₂) v
  | caseLit {env scrutinee table value branch s₁ u₁ s₂ u₂ v} :
      Eval run env scrutinee s₁ u₁ (.lit value) →
      table.select value = some branch →
      Eval run env branch s₂ u₂ v →
      Eval run env (.case scrutinee table) (s₁ + s₂ + 1) (u₁ + u₂) v
  | jay {env base s u v} :
      Eval run env base s u v → Eval run env (.jay base) (s + 1) u v
  | prim {env operation arguments s u v w} :
      Eval run env arguments s u v → Ground v → run.delta operation v = some w →
      Eval run env (.prim operation arguments) (s + 1) u w
  | hprim {env operation arguments s₁ u₁ w s₂ u₂ v} :
      Eval run env arguments s₁ u₁ w →
      Eval run (w.bindAll .nil) (run.higher operation) s₂ u₂ v →
      Eval run env (.hprim operation arguments) (s₁ + s₂ + 1) (u₁ + u₂) v

/-- evaluation is deterministic in its value, cost and unfolding count. -/
theorem Eval.deterministic {run env expr s u v} (first : Eval run env expr s u v) :
    ∀ {s' u' v'}, Eval run env expr s' u' v' → s = s' ∧ u = u' ∧ v = v' := by
  induction first with
  | var found =>
      intro _ _ _ second
      cases second with
      | var found' => rw [found] at found'; cases found'; exact ⟨rfl, rfl, rfl⟩
  | lam => intro _ _ _ second; cases second; exact ⟨rfl, rfl, rfl⟩
  | lit => intro _ _ _ second; cases second; exact ⟨rfl, rfl, rfl⟩
  | unit => intro _ _ _ second; cases second; exact ⟨rfl, rfl, rfl⟩
  | nil => intro _ _ _ second; cases second; exact ⟨rfl, rfl, rfl⟩
  | pair _ _ ihHead ihTail =>
      intro _ _ _ second
      cases second with
      | pair a b =>
          obtain ⟨rfl, rfl, rfl⟩ := ihHead a
          obtain ⟨rfl, rfl, rfl⟩ := ihTail b
          exact ⟨rfl, rfl, rfl⟩
  | con _ ih =>
      intro _ _ _ second
      cases second with
      | con a => obtain ⟨rfl, rfl, rfl⟩ := ih a; exact ⟨rfl, rfl, rfl⟩
  | glob found _ ih =>
      intro _ _ _ second
      cases second with
      | glob found' a =>
          rw [found] at found'; cases found'
          obtain ⟨rfl, rfl, rfl⟩ := ih a; exact ⟨rfl, rfl, rfl⟩
  | app _ _ _ ihFunction ihArgument ihBody =>
      intro _ _ _ second
      cases second with
      | app a b c =>
          obtain ⟨rfl, rfl, same⟩ := ihFunction a
          cases same
          obtain ⟨rfl, rfl, rfl⟩ := ihArgument b
          obtain ⟨rfl, rfl, rfl⟩ := ihBody c
          exact ⟨rfl, rfl, rfl⟩
  | letE _ _ ihBound ihBody =>
      intro _ _ _ second
      cases second with
      | letE a b =>
          obtain ⟨rfl, rfl, rfl⟩ := ihBound a
          obtain ⟨rfl, rfl, rfl⟩ := ihBody b
          exact ⟨rfl, rfl, rfl⟩
  | caseCon _ chosen _ ihScrutinee ihBranch =>
      intro _ _ _ second
      cases second with
      | caseCon a chosen' b =>
          obtain ⟨rfl, rfl, same⟩ := ihScrutinee a
          cases same
          rw [chosen] at chosen'; cases chosen'
          obtain ⟨rfl, rfl, rfl⟩ := ihBranch b
          exact ⟨rfl, rfl, rfl⟩
      | caseLit a _ _ =>
          obtain ⟨_, _, same⟩ := ihScrutinee a
          cases same
  | caseLit _ chosen _ ihScrutinee ihBranch =>
      intro _ _ _ second
      cases second with
      | caseCon a _ _ =>
          obtain ⟨_, _, same⟩ := ihScrutinee a
          cases same
      | caseLit a chosen' b =>
          obtain ⟨rfl, rfl, same⟩ := ihScrutinee a
          cases same
          rw [chosen] at chosen'; cases chosen'
          obtain ⟨rfl, rfl, rfl⟩ := ihBranch b
          exact ⟨rfl, rfl, rfl⟩
  | jay _ ih =>
      intro _ _ _ second
      cases second with
      | jay a => obtain ⟨rfl, rfl, rfl⟩ := ih a; exact ⟨rfl, rfl, rfl⟩
  | prim _ _ table ih =>
      intro _ _ _ second
      cases second with
      | prim a _ table' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih a
          rw [table] at table'; cases table'
          exact ⟨rfl, rfl, rfl⟩
  | hprim _ _ ihArguments ihBody =>
      intro _ _ _ second
      cases second with
      | hprim a b =>
          obtain ⟨rfl, rfl, rfl⟩ := ihArguments a
          obtain ⟨rfl, rfl, rfl⟩ := ihBody b
          exact ⟨rfl, rfl, rfl⟩

end LambdaP
