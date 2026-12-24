/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-24
-/
import LambdaP.Basic

/-!
# runtimes which share global values

a runtime may evaluate each global once and reuse its value, as Lean does for
closed terms. such a run is matched by an unshared run with the same value,
so conservativity carries over. the unfolding count of the shared run is not
a depth bound; see the counterexample in the examples.
-/

namespace LambdaP

/-- the values of the globals evaluated so far. -/
abbrev Cache := Name → Option Val

/-- records the value of one global. -/
def Cache.set (cache : Cache) (name : Name) (value : Val) : Cache :=
  fun wanted => if wanted = name then some value else cache wanted

/-- strict evaluation with shared globals. the number is the count of partial
unfoldings which the run actually performs. -/
inductive Shared (run : Runtime) : Cache → Val → Expr → Cache → Nat → Val → Prop where
  | var {c env index value} :
      env.look index = some value → Shared run c env (.var index) c 0 value
  | lam {c env body} : Shared run c env (.lam body) c 0 (.clos env body)
  | lit {c env value} : Shared run c env (.lit value) c 0 (.lit value)
  | unit {c env} : Shared run c env .unit c 0 .erased
  | nil {c env} : Shared run c env .nil c 0 .nil
  | pair {c c₁ c₂ env head tail u₁ v₁ u₂ v₂} :
      Shared run c env head c₁ u₁ v₁ → Shared run c₁ env tail c₂ u₂ v₂ →
      Shared run c env (.pair head tail) c₂ (u₁ + u₂) (.pair v₁ v₂)
  | con {c c' env tag fields u v} :
      Shared run c env fields c' u v → Shared run c env (.con tag fields) c' u (.con tag v)
  | hit {c env name v} : c name = some v → Shared run c env (.glob name) c 0 v
  | miss {c c' env name body u v} :
      c name = none → run.globals name = some body → Shared run c .nil body c' u v →
      Shared run c env (.glob name) (c'.set name v) (u + name.weight) v
  | app {c c₁ c₂ c₃ env function argument closed body u₁ u₂ w u₃ v} :
      Shared run c env function c₁ u₁ (.clos closed body) →
      Shared run c₁ env argument c₂ u₂ w →
      Shared run c₂ (.pair w closed) body c₃ u₃ v →
      Shared run c env (.app function argument) c₃ (u₁ + u₂ + u₃) v
  | letE {c c₁ c₂ env bound body u₁ w u₂ v} :
      Shared run c env bound c₁ u₁ w → Shared run c₁ (.pair w env) body c₂ u₂ v →
      Shared run c env (.letE bound body) c₂ (u₁ + u₂) v
  | caseCon {c c₁ c₂ env scrutinee table tag fields branch u₁ u₂ v} :
      Shared run c env scrutinee c₁ u₁ (.con tag fields) →
      table.select tag = some branch →
      Shared run c₁ (fields.extend env) branch c₂ u₂ v →
      Shared run c env (.case scrutinee table) c₂ (u₁ + u₂) v
  | caseLit {c c₁ c₂ env scrutinee table value branch u₁ u₂ v} :
      Shared run c env scrutinee c₁ u₁ (.lit value) →
      table.select value = some branch →
      Shared run c₁ env branch c₂ u₂ v →
      Shared run c env (.case scrutinee table) c₂ (u₁ + u₂) v
  | jay {c c' env base u v} :
      Shared run c env base c' u v → Shared run c env (.jay base) c' u v
  | prim {c c' env operation arguments u v w} :
      Shared run c env arguments c' u v → Ground v → run.delta operation v = some w →
      Shared run c env (.prim operation arguments) c' u w
  | hprim {c c₁ c₂ env operation arguments u₁ w u₂ v} :
      Shared run c env arguments c₁ u₁ w →
      Shared run c₁ (w.bindAll .nil) (run.higher operation) c₂ u₂ v →
      Shared run c env (.hprim operation arguments) c₂ (u₁ + u₂) v

/-- every cached value is what an unshared evaluation of the global returns. -/
def Cache.Sound (run : Runtime) (cache : Cache) : Prop :=
  ∀ name value, cache name = some value → ∃ s u, Eval run .nil (.glob name) s u value

/-- the empty cache is sound. -/
theorem Cache.sound_empty (run : Runtime) : Cache.Sound run fun _ => none := by
  intro _ _ found
  cases found

/-- **sharing is unobservable.** a shared run has an unshared run with the same
value, possibly at a much greater cost, and leaves a sound cache. -/
theorem Shared.unshare {run c env e c' n v} (shared : Shared run c env e c' n v) :
    Cache.Sound run c → (∃ s u, Eval run env e s u v) ∧ Cache.Sound run c' := by
  induction shared with
  | var found => intro sound; exact ⟨⟨_, _, .var found⟩, sound⟩
  | lam => intro sound; exact ⟨⟨_, _, .lam⟩, sound⟩
  | lit => intro sound; exact ⟨⟨_, _, .lit⟩, sound⟩
  | unit => intro sound; exact ⟨⟨_, _, .unit⟩, sound⟩
  | nil => intro sound; exact ⟨⟨_, _, .nil⟩, sound⟩
  | pair _ _ ihHead ihTail =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound₁⟩ := ihHead sound
      obtain ⟨⟨_, _, b⟩, sound₂⟩ := ihTail sound₁
      exact ⟨⟨_, _, .pair a b⟩, sound₂⟩
  | con _ ih =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound'⟩ := ih sound
      exact ⟨⟨_, _, .con a⟩, sound'⟩
  | hit found =>
      intro sound
      obtain ⟨s, u, a⟩ := sound _ _ found
      cases a with
      | glob defined body => exact ⟨⟨_, _, .glob defined body⟩, sound⟩
  | @miss c c' env name body u v _ defined _ ih =>
      intro sound
      obtain ⟨⟨s, z, a⟩, sound'⟩ := ih sound
      refine ⟨⟨_, _, .glob defined a⟩, ?_⟩
      intro wanted value found
      unfold Cache.set at found
      by_cases same : wanted = name
      · simp [same] at found
        subst found
        subst same
        exact ⟨_, _, .glob defined a⟩
      · simp [same] at found
        exact sound' wanted value found
  | app _ _ _ ihF ihA ihB =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound₁⟩ := ihF sound
      obtain ⟨⟨_, _, b⟩, sound₂⟩ := ihA sound₁
      obtain ⟨⟨_, _, d⟩, sound₃⟩ := ihB sound₂
      exact ⟨⟨_, _, .app a b d⟩, sound₃⟩
  | letE _ _ ihBound ihBody =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound₁⟩ := ihBound sound
      obtain ⟨⟨_, _, b⟩, sound₂⟩ := ihBody sound₁
      exact ⟨⟨_, _, .letE a b⟩, sound₂⟩
  | caseCon _ chosen _ ihS ihB =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound₁⟩ := ihS sound
      obtain ⟨⟨_, _, b⟩, sound₂⟩ := ihB sound₁
      exact ⟨⟨_, _, .caseCon a chosen b⟩, sound₂⟩
  | caseLit _ chosen _ ihS ihB =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound₁⟩ := ihS sound
      obtain ⟨⟨_, _, b⟩, sound₂⟩ := ihB sound₁
      exact ⟨⟨_, _, .caseLit a chosen b⟩, sound₂⟩
  | jay _ ih =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound'⟩ := ih sound
      exact ⟨⟨_, _, .jay a⟩, sound'⟩
  | prim _ ground table ih =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound'⟩ := ih sound
      exact ⟨⟨_, _, .prim a ground table⟩, sound'⟩
  | hprim _ _ ihA ihB =>
      intro sound
      obtain ⟨⟨_, _, a⟩, sound₁⟩ := ihA sound
      obtain ⟨⟨_, _, b⟩, sound₂⟩ := ihB sound₁
      exact ⟨⟨_, _, .hprim a b⟩, sound₂⟩

end LambdaP
