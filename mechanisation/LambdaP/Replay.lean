/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Basic

/-!
# the exact replay count of a sharing run

a sharing runtime which stores with each cached value the unfolding count of
its unshared evaluation, and adds the stored number at a hit, computes exactly
the count of the unshared run without ever performing that run. so sharing does
not lose the depth bound, though the runtime has to record it on purpose.
-/

namespace LambdaP

/-- the cached values with the unshared unfolding count of each. -/
abbrev CountedCache := Name → Option (Val × Nat)

/-- records one global. -/
def CountedCache.set (cache : CountedCache) (name : Name) (entry : Val × Nat) : CountedCache :=
  fun wanted => if wanted = name then some entry else cache wanted

/-- strict evaluation with shared globals, adding up the counts of the replay
rather than of the work done. -/
inductive Counted (run : Runtime) : CountedCache → Val → Expr → CountedCache → Nat → Val → Prop where
  | var {c env index value} :
      env.look index = some value → Counted run c env (.var index) c 0 value
  | lam {c env body} : Counted run c env (.lam body) c 0 (.clos env body)
  | lit {c env value} : Counted run c env (.lit value) c 0 (.lit value)
  | unit {c env} : Counted run c env .unit c 0 .erased
  | nil {c env} : Counted run c env .nil c 0 .nil
  | pair {c c₁ c₂ env head tail u₁ v₁ u₂ v₂} :
      Counted run c env head c₁ u₁ v₁ → Counted run c₁ env tail c₂ u₂ v₂ →
      Counted run c env (.pair head tail) c₂ (u₁ + u₂) (.pair v₁ v₂)
  | con {c c' env tag fields u v} :
      Counted run c env fields c' u v → Counted run c env (.con tag fields) c' u (.con tag v)
  | hit {c env name v n} : c name = some (v, n) → Counted run c env (.glob name) c n v
  | miss {c c' env name body u v} :
      c name = none → run.globals name = some body → Counted run c .nil body c' u v →
      Counted run c env (.glob name) (c'.set name (v, u + name.weight)) (u + name.weight) v
  | app {c c₁ c₂ c₃ env function argument closed body u₁ u₂ w u₃ v} :
      Counted run c env function c₁ u₁ (.clos closed body) →
      Counted run c₁ env argument c₂ u₂ w →
      Counted run c₂ (.pair w closed) body c₃ u₃ v →
      Counted run c env (.app function argument) c₃ (u₁ + u₂ + u₃) v
  | letE {c c₁ c₂ env bound body u₁ w u₂ v} :
      Counted run c env bound c₁ u₁ w → Counted run c₁ (.pair w env) body c₂ u₂ v →
      Counted run c env (.letE bound body) c₂ (u₁ + u₂) v
  | caseCon {c c₁ c₂ env scrutinee table tag fields branch u₁ u₂ v} :
      Counted run c env scrutinee c₁ u₁ (.con tag fields) →
      table.select tag = some branch →
      Counted run c₁ (fields.extend env) branch c₂ u₂ v →
      Counted run c env (.case scrutinee table) c₂ (u₁ + u₂) v
  | caseLit {c c₁ c₂ env scrutinee table value branch u₁ u₂ v} :
      Counted run c env scrutinee c₁ u₁ (.lit value) →
      table.select value = some branch →
      Counted run c₁ env branch c₂ u₂ v →
      Counted run c env (.case scrutinee table) c₂ (u₁ + u₂) v
  | jay {c c' env base u v} :
      Counted run c env base c' u v → Counted run c env (.jay base) c' u v
  | prim {c c' env operation arguments u v w} :
      Counted run c env arguments c' u v → Ground v → run.delta operation v = some w →
      Counted run c env (.prim operation arguments) c' u w
  | hprim {c c₁ c₂ env operation arguments u₁ w u₂ v} :
      Counted run c env arguments c₁ u₁ w →
      Counted run c₁ (.pair w .nil) (run.higher operation) c₂ u₂ v →
      Counted run c env (.hprim operation arguments) c₂ (u₁ + u₂) v

/-- every cached entry is the value and the count of an unshared evaluation of
its global. -/
def CountedCache.Sound (run : Runtime) (cache : CountedCache) : Prop :=
  ∀ name value count, cache name = some (value, count) →
    ∃ steps, Eval run .nil (.glob name) steps count value

/-- the empty cache is sound. -/
theorem CountedCache.sound_empty (run : Runtime) :
    CountedCache.Sound run (fun _ => none) := by
  intro _ _ _ found
  cases found

/-- **exact replay.** a counted run has an unshared run with the same value
and exactly the counted number of partial unfoldings. -/
theorem Counted.replay {run cache env expr cache' count value}
    (ran : Counted run cache env expr cache' count value) :
    CountedCache.Sound run cache →
      (∃ steps, Eval run env expr steps count value) ∧ CountedCache.Sound run cache' := by
  induction ran with
  | var found => intro sound; exact ⟨⟨_, .var found⟩, sound⟩
  | lam => intro sound; exact ⟨⟨_, .lam⟩, sound⟩
  | lit => intro sound; exact ⟨⟨_, .lit⟩, sound⟩
  | unit => intro sound; exact ⟨⟨_, .unit⟩, sound⟩
  | nil => intro sound; exact ⟨⟨_, .nil⟩, sound⟩
  | pair _ _ ihHead ihTail =>
      intro sound
      obtain ⟨⟨_, a⟩, sound₁⟩ := ihHead sound
      obtain ⟨⟨_, b⟩, sound₂⟩ := ihTail sound₁
      exact ⟨⟨_, .pair a b⟩, sound₂⟩
  | con _ ih =>
      intro sound
      obtain ⟨⟨_, a⟩, sound'⟩ := ih sound
      exact ⟨⟨_, .con a⟩, sound'⟩
  | hit found =>
      intro sound
      obtain ⟨steps, a⟩ := sound _ _ _ found
      cases a with
      | glob defined body => exact ⟨⟨_, .glob defined body⟩, sound⟩
  | @miss c c' env name body u v _ defined _ ih =>
      intro sound
      obtain ⟨⟨_, a⟩, sound'⟩ := ih sound
      refine ⟨⟨_, .glob defined a⟩, ?_⟩
      intro wanted value count found
      unfold CountedCache.set at found
      by_cases same : wanted = name
      · rw [ite_eq_left same] at found
        cases found
        subst same
        exact ⟨_, .glob defined a⟩
      · rw [ite_eq_right same] at found
        exact sound' wanted value count found
  | app _ _ _ ihFunction ihArgument ihBody =>
      intro sound
      obtain ⟨⟨_, a⟩, sound₁⟩ := ihFunction sound
      obtain ⟨⟨_, b⟩, sound₂⟩ := ihArgument sound₁
      obtain ⟨⟨_, d⟩, sound₃⟩ := ihBody sound₂
      exact ⟨⟨_, .app a b d⟩, sound₃⟩
  | letE _ _ ihBound ihBody =>
      intro sound
      obtain ⟨⟨_, a⟩, sound₁⟩ := ihBound sound
      obtain ⟨⟨_, b⟩, sound₂⟩ := ihBody sound₁
      exact ⟨⟨_, .letE a b⟩, sound₂⟩
  | caseCon _ chosen _ ihScrutinee ihBranch =>
      intro sound
      obtain ⟨⟨_, a⟩, sound₁⟩ := ihScrutinee sound
      obtain ⟨⟨_, b⟩, sound₂⟩ := ihBranch sound₁
      exact ⟨⟨_, .caseCon a chosen b⟩, sound₂⟩
  | caseLit _ chosen _ ihScrutinee ihBranch =>
      intro sound
      obtain ⟨⟨_, a⟩, sound₁⟩ := ihScrutinee sound
      obtain ⟨⟨_, b⟩, sound₂⟩ := ihBranch sound₁
      exact ⟨⟨_, .caseLit a chosen b⟩, sound₂⟩
  | jay _ ih =>
      intro sound
      obtain ⟨⟨_, a⟩, sound'⟩ := ih sound
      exact ⟨⟨_, .jay a⟩, sound'⟩
  | prim _ ground table ih =>
      intro sound
      obtain ⟨⟨_, a⟩, sound'⟩ := ih sound
      exact ⟨⟨_, .prim a ground table⟩, sound'⟩
  | hprim _ _ ihArguments ihBody =>
      intro sound
      obtain ⟨⟨_, a⟩, sound₁⟩ := ihArguments sound
      obtain ⟨⟨_, b⟩, sound₂⟩ := ihBody sound₁
      exact ⟨⟨_, .hprim a b⟩, sound₂⟩

end LambdaP
