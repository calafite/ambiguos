/-
author: Walter Linhares
created: 2026-12-25
modified: 2026-12-25
-/

import LambdaP.Sharing

/-!
# the references of a sharing run

a sharing run looks a global up in its table at every reference. it unfolds a partial constant only
when the table has no value for it. the relation below has the rules of the sharing evaluator and a
second number, which counts every reference to a partial constant, those found in the table
included. forgetting that number gives back the sharing evaluator, and every sharing run has exactly
one such number.
-/

namespace LambdaP

/-- **strict evaluation with shared globals and a count of references.** the first number is the
count of partial unfoldings of the sharing evaluator. the second number adds one at every reference
to a partial constant, whether its value is computed or found in the table. -/
inductive Referenced (run : Runtime) : Cache → Val → Expr → Cache → Nat → Nat → Val → Prop where
  | var {c env index value} :
      env.look index = some value → Referenced run c env (.var index) c 0 0 value
  | lam {c env body} : Referenced run c env (.lam body) c 0 0 (.clos env body)
  | lit {c env value} : Referenced run c env (.lit value) c 0 0 (.lit value)
  | unit {c env} : Referenced run c env .unit c 0 0 .erased
  | nil {c env} : Referenced run c env .nil c 0 0 .nil
  | pair {c c₁ c₂ env head tail u₁ n₁ v₁ u₂ n₂ v₂} :
      Referenced run c env head c₁ u₁ n₁ v₁ → Referenced run c₁ env tail c₂ u₂ n₂ v₂ →
      Referenced run c env (.pair head tail) c₂ (u₁ + u₂) (n₁ + n₂) (.pair v₁ v₂)
  | con {c c' env tag fields u n v} :
      Referenced run c env fields c' u n v →
      Referenced run c env (.con tag fields) c' u n (.con tag v)
  /-- a reference found in the table is no unfolding, but it is a reference. -/
  | hit {c env name v} :
      c name = some v → Referenced run c env (.glob name) c 0 name.weight v
  /-- a reference not found in the table is an unfolding and a reference. -/
  | miss {c c' env name body u n v} :
      c name = none → run.globals name = some body → Referenced run c .nil body c' u n v →
      Referenced run c env (.glob name) (c'.set name v) (u + name.weight) (n + name.weight) v
  | app {c c₁ c₂ c₃ env function argument closed body u₁ n₁ u₂ n₂ w u₃ n₃ v} :
      Referenced run c env function c₁ u₁ n₁ (.clos closed body) →
      Referenced run c₁ env argument c₂ u₂ n₂ w →
      Referenced run c₂ (.pair w closed) body c₃ u₃ n₃ v →
      Referenced run c env (.app function argument) c₃ (u₁ + u₂ + u₃) (n₁ + n₂ + n₃) v
  | letE {c c₁ c₂ env bound body u₁ n₁ w u₂ n₂ v} :
      Referenced run c env bound c₁ u₁ n₁ w → Referenced run c₁ (.pair w env) body c₂ u₂ n₂ v →
      Referenced run c env (.letE bound body) c₂ (u₁ + u₂) (n₁ + n₂) v
  | caseCon {c c₁ c₂ env scrutinee table tag fields branch u₁ n₁ u₂ n₂ v} :
      Referenced run c env scrutinee c₁ u₁ n₁ (.con tag fields) →
      table.select tag = some branch →
      Referenced run c₁ (fields.extend env) branch c₂ u₂ n₂ v →
      Referenced run c env (.case scrutinee table) c₂ (u₁ + u₂) (n₁ + n₂) v
  | caseLit {c c₁ c₂ env scrutinee table value branch u₁ n₁ u₂ n₂ v} :
      Referenced run c env scrutinee c₁ u₁ n₁ (.lit value) →
      table.select value = some branch →
      Referenced run c₁ env branch c₂ u₂ n₂ v →
      Referenced run c env (.case scrutinee table) c₂ (u₁ + u₂) (n₁ + n₂) v
  | jay {c c' env base u n v} :
      Referenced run c env base c' u n v → Referenced run c env (.jay base) c' u n v
  | prim {c c' env operation arguments u n v w} :
      Referenced run c env arguments c' u n v → Ground v → run.delta operation v = some w →
      Referenced run c env (.prim operation arguments) c' u n w
  | hprim {c c₁ c₂ env operation arguments u₁ n₁ w u₂ n₂ v} :
      Referenced run c env arguments c₁ u₁ n₁ w →
      Referenced run c₁ (w.bindAll .nil) (run.higher operation) c₂ u₂ n₂ v →
      Referenced run c env (.hprim operation arguments) c₂ (u₁ + u₂) (n₁ + n₂) v

variable {run : Runtime} {c c' c₁ c₂ : Cache} {env : Val} {e : Expr} {u u' n n' : Nat} {v v' : Val}

/-- a run which counts references is a sharing run with the same table, unfoldings and value. -/
theorem Referenced.shared (ran : Referenced run c env e c' u n v) : Shared run c env e c' u v := by
  induction ran with
  | var found => exact .var found
  | lam => exact .lam
  | lit => exact .lit
  | unit => exact .unit
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ a => exact .con a
  | hit found => exact .hit found
  | miss missing defined _ a => exact .miss missing defined a
  | app _ _ _ a b d => exact .app a b d
  | letE _ _ a b => exact .letE a b
  | caseCon _ chosen _ a b => exact .caseCon a chosen b
  | caseLit _ chosen _ a b => exact .caseLit a chosen b
  | jay _ a => exact .jay a
  | prim _ ground table a => exact .prim a ground table
  | hprim _ _ a b => exact .hprim a b

/-- every sharing run has a number of references. -/
theorem Shared.referenced (ran : Shared run c env e c' u v) :
    ∃ n, Referenced run c env e c' u n v := by
  induction ran with
  | var found => exact ⟨_, .var found⟩
  | lam => exact ⟨_, .lam⟩
  | lit => exact ⟨_, .lit⟩
  | unit => exact ⟨_, .unit⟩
  | nil => exact ⟨_, .nil⟩
  | pair _ _ a b => exact ⟨_, .pair a.choose_spec b.choose_spec⟩
  | con _ a => exact ⟨_, .con a.choose_spec⟩
  | hit found => exact ⟨_, .hit found⟩
  | miss missing defined _ a => exact ⟨_, .miss missing defined a.choose_spec⟩
  | app _ _ _ a b d => exact ⟨_, .app a.choose_spec b.choose_spec d.choose_spec⟩
  | letE _ _ a b => exact ⟨_, .letE a.choose_spec b.choose_spec⟩
  | caseCon _ chosen _ a b => exact ⟨_, .caseCon a.choose_spec chosen b.choose_spec⟩
  | caseLit _ chosen _ a b => exact ⟨_, .caseLit a.choose_spec chosen b.choose_spec⟩
  | jay _ a => exact ⟨_, .jay a.choose_spec⟩
  | prim _ ground table a => exact ⟨_, .prim a.choose_spec ground table⟩
  | hprim _ _ a b => exact ⟨_, .hprim a.choose_spec b.choose_spec⟩

/-- **the count of references agrees with the sharing evaluator**: the runs are the same, with the
same table, the same unfoldings and the same value. -/
theorem shared_iff_referenced :
    Shared run c env e c' u v ↔ ∃ n, Referenced run c env e c' u n v :=
  ⟨Shared.referenced, fun ⟨_, ran⟩ => ran.shared⟩

/-- every unfolding is a reference. -/
theorem Referenced.unfoldings_le (ran : Referenced run c env e c' u n v) : u ≤ n := by
  induction ran <;> omega

/-- **a run has one number of references**, and one table, count of unfoldings and value. -/
theorem Referenced.deterministic (first : Referenced run c env e c₁ u n v) :
    ∀ {c₂ u' n' v'}, Referenced run c env e c₂ u' n' v' →
      c₁ = c₂ ∧ u = u' ∧ n = n' ∧ v = v' := by
  induction first with
  | var | lam | lit | unit | nil => intro _ _ _ _ second; cases second; grind
  | pair _ _ a b =>
    intro _ _ _ _ second
    cases second with
    | pair x y =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a x
      obtain ⟨rfl, rfl, rfl, rfl⟩ := b y
      exact ⟨rfl, rfl, rfl, rfl⟩
  | con _ a =>
    intro _ _ _ _ second
    cases second with
    | con x => obtain ⟨rfl, rfl, rfl, rfl⟩ := a x; exact ⟨rfl, rfl, rfl, rfl⟩
  | hit found =>
    intro _ _ _ _ second
    cases second with
    | hit found' => rw [found] at found'; cases found'; exact ⟨rfl, rfl, rfl, rfl⟩
    | miss missing _ _ => rw [found] at missing; cases missing
  | miss missing defined _ a =>
    intro _ _ _ _ second
    cases second with
    | hit found => rw [missing] at found; cases found
    | miss _ defined' x =>
      rw [defined] at defined'; cases defined'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a x
      exact ⟨rfl, rfl, rfl, rfl⟩
  | app _ _ _ a b d =>
    intro _ _ _ _ second
    cases second with
    | app x y z =>
      obtain ⟨rfl, rfl, rfl, same⟩ := a x
      cases same
      obtain ⟨rfl, rfl, rfl, rfl⟩ := b y
      obtain ⟨rfl, rfl, rfl, rfl⟩ := d z
      exact ⟨rfl, rfl, rfl, rfl⟩
  | letE _ _ a b =>
    intro _ _ _ _ second
    cases second with
    | letE x y =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a x
      obtain ⟨rfl, rfl, rfl, rfl⟩ := b y
      exact ⟨rfl, rfl, rfl, rfl⟩
  | caseCon _ chosen _ a b =>
    intro _ _ _ _ second
    cases second with
    | caseCon x chosen' y =>
      obtain ⟨rfl, rfl, rfl, same⟩ := a x
      cases same
      rw [chosen] at chosen'; cases chosen'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := b y
      exact ⟨rfl, rfl, rfl, rfl⟩
    | caseLit x _ _ => cases (a x).2.2.2
  | caseLit _ chosen _ a b =>
    intro _ _ _ _ second
    cases second with
    | caseCon x _ _ => cases (a x).2.2.2
    | caseLit x chosen' y =>
      obtain ⟨rfl, rfl, rfl, same⟩ := a x
      cases same
      rw [chosen] at chosen'; cases chosen'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := b y
      exact ⟨rfl, rfl, rfl, rfl⟩
  | jay _ a =>
    intro _ _ _ _ second
    cases second with
    | jay x => obtain ⟨rfl, rfl, rfl, rfl⟩ := a x; exact ⟨rfl, rfl, rfl, rfl⟩
  | prim _ _ table a =>
    intro _ _ _ _ second
    cases second with
    | prim x _ table' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a x
      rw [table] at table'; cases table'
      exact ⟨rfl, rfl, rfl, rfl⟩
  | hprim _ _ a b =>
    intro _ _ _ _ second
    cases second with
    | hprim x y =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a x
      obtain ⟨rfl, rfl, rfl, rfl⟩ := b y
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- **the sharing run of a closed expression makes a given number of references** to partial
constants, some of which are unfoldings: a run from the empty table has these two numbers and
returns the value, and every sharing run of the expression from the empty table does. the references
which are no unfoldings are found in the table. -/
def MakesReferences (run : Runtime) (e : Expr) (unfoldings references : Nat) (value : Val) :
    Prop :=
  (∃ cache, Referenced run (fun _ => none) .nil e cache unfoldings references value) ∧
    ∀ {cache u n v}, Referenced run (fun _ => none) .nil e cache u n v →
      u = unfoldings ∧ n = references ∧ v = value

/-- one run gives the two numbers. -/
theorem Referenced.makes (ran : Referenced run (fun _ => none) .nil e c' u n v) :
    MakesReferences run e u n v :=
  ⟨⟨_, ran⟩, fun other => (other.deterministic ran).2⟩

end LambdaP
