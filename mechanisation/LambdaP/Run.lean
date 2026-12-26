/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-24
-/
import LambdaP.Basic
import LambdaP.Sharing

/-!
# executable evaluators

fuel-bounded functions for the unshared and the sharing semantics, each with
a soundness proof into its relation. they serve only to compute concrete
examples.
-/

namespace LambdaP

/-- the unshared evaluator: value, steps and partial unfoldings. -/
def eval (run : Runtime) : Nat → Val → Expr → Option (Val × Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, env, expr =>
    match expr with
    | .var index => (env.look index).map fun value => (value, 0, 0)
    | .lam body => some (.clos env body, 0, 0)
    | .lit value => some (.lit value, 0, 0)
    | .unit => some (.erased, 0, 0)
    | .nil => some (.nil, 0, 0)
    | .pair head tail =>
      match eval run fuel env head, eval run fuel env tail with
      | some (v, s, u), some (w, t, z) => some (.pair v w, s + t, u + z)
      | _, _ => none
    | .con tag fields =>
      match eval run fuel env fields with
      | some (v, s, u) => some (.con tag v, s, u)
      | none => none
    | .glob name =>
      match run.globals name with
      | some body =>
        match eval run fuel .nil body with
        | some (v, s, u) => some (v, s + 1, u + name.weight)
        | none => none
      | none => none
    | .app function argument =>
      match eval run fuel env function, eval run fuel env argument with
      | some (.clos closed body, s, u), some (w, t, z) =>
        match eval run fuel (.pair w closed) body with
        | some (v, r, y) => some (v, s + t + r + 1, u + z + y)
        | none => none
      | _, _ => none
    | .letE bound body =>
      match eval run fuel env bound with
      | some (w, s, u) =>
        match eval run fuel (.pair w env) body with
        | some (v, t, z) => some (v, s + t, u + z)
        | none => none
      | none => none
    | .case scrutinee table =>
      match eval run fuel env scrutinee with
      | some (.con tag fields, s, u) =>
        match table.select tag with
        | some branch =>
          match eval run fuel (fields.extend env) branch with
          | some (v, t, z) => some (v, s + t + 1, u + z)
          | none => none
        | none => none
      | some (.lit value, s, u) =>
        match table.select value with
        | some branch =>
          match eval run fuel env branch with
          | some (v, t, z) => some (v, s + t + 1, u + z)
          | none => none
        | none => none
      | _ => none
    | .jay base =>
      match eval run fuel env base with
      | some (v, s, u) => some (v, s + 1, u)
      | none => none
    | .hprim operation arguments =>
      match eval run fuel env arguments with
      | some (w, s, u) =>
        match eval run fuel (w.bindAll .nil) (run.higher operation) with
        | some (v, t, z) => some (v, s + t + 1, u + z)
        | none => none
      | none => none
    | _ => none

/-- every computed run is a derivation. -/
theorem eval_sound (run : Runtime) :
    ∀ fuel env expr v s u, eval run fuel env expr = some (v, s, u) →
      Eval run env expr s u v := by
  intro fuel
  induction fuel with
  | zero => intro env expr v s u found; simp [eval] at found
  | succ fuel ih =>
      intro env expr v s u found
      cases expr with
      | var index =>
          simp [eval] at found
          obtain ⟨w, looked, rfl, rfl, rfl⟩ := found
          exact .var looked
      | lam body => simp [eval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .lam
      | lit value => simp [eval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .lit
      | unit => simp [eval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .unit
      | nil => simp [eval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .nil
      | pair head tail =>
          simp only [eval] at found
          split at found
          · rename_i a b c d e f first second
            cases found
            exact .pair (ih _ _ _ _ _ first) (ih _ _ _ _ _ second)
          · cases found
      | con tag fields =>
          simp only [eval] at found
          split at found
          · rename_i a b c first
            cases found
            exact .con (ih _ _ _ _ _ first)
          · cases found
      | glob name =>
          simp only [eval] at found
          split at found
          · rename_i body defined
            split at found
            · rename_i a b c first
              cases found
              exact .glob defined (ih _ _ _ _ _ first)
            · cases found
          · cases found
      | app function argument =>
          simp only [eval] at found
          split at found
          · rename_i closed body a b w c d first second
            split at found
            · rename_i x y z third
              cases found
              exact .app (ih _ _ _ _ _ first) (ih _ _ _ _ _ second) (ih _ _ _ _ _ third)
            · cases found
          · cases found
      | letE bound body =>
          simp only [eval] at found
          split at found
          · rename_i w a b first
            split at found
            · rename_i x y z second
              cases found
              exact .letE (ih _ _ _ _ _ first) (ih _ _ _ _ _ second)
            · cases found
          · cases found
      | case scrutinee table =>
          simp only [eval] at found
          split at found
          · rename_i tag fields a b first
            split at found
            · rename_i branch chosen
              split at found
              · rename_i x y z second
                cases found
                exact .caseCon (ih _ _ _ _ _ first) chosen (ih _ _ _ _ _ second)
              · cases found
            · cases found
          · rename_i value a b first
            split at found
            · rename_i branch chosen
              split at found
              · rename_i x y z second
                cases found
                exact .caseLit (ih _ _ _ _ _ first) chosen (ih _ _ _ _ _ second)
              · cases found
            · cases found
          · cases found
      | jay base =>
          simp only [eval] at found
          split at found
          · rename_i a b c first
            cases found
            exact .jay (ih _ _ _ _ _ first)
          · cases found
      | alt => simp [eval] at found
      | dflt => simp [eval] at found
      | noalt => simp [eval] at found
      | prim => simp [eval] at found
      | hprim operation arguments =>
          simp only [eval] at found
          split at found
          · rename_i w a b first
            split at found
            · rename_i x y z second
              cases found
              exact .hprim (ih _ _ _ _ _ first) (ih _ _ _ _ _ second)
            · cases found
          · cases found
      | trap => simp [eval] at found

/-- the sharing evaluator: value, cache and partial unfoldings performed. -/
def seval (run : Runtime) : Nat → Cache → Val → Expr → Option (Val × Cache × Nat)
  | 0, _, _, _ => none
  | fuel + 1, c, env, expr =>
    match expr with
    | .var index => (env.look index).map fun value => (value, c, 0)
    | .lam body => some (.clos env body, c, 0)
    | .unit => some (.erased, c, 0)
    | .nil => some (.nil, c, 0)
    | .pair head tail =>
      match seval run fuel c env head with
      | some (v, c₁, u) =>
        match seval run fuel c₁ env tail with
        | some (w, c₂, z) => some (.pair v w, c₂, u + z)
        | none => none
      | none => none
    | .con tag fields =>
      match seval run fuel c env fields with
      | some (v, c₁, u) => some (.con tag v, c₁, u)
      | none => none
    | .glob name =>
      match c name with
      | some v => some (v, c, 0)
      | none =>
        match run.globals name with
        | some body =>
          match seval run fuel c .nil body with
          | some (v, c₁, u) => some (v, c₁.set name v, u + name.weight)
          | none => none
        | none => none
    | .app function argument =>
      match seval run fuel c env function with
      | some (.clos closed body, c₁, u) =>
        match seval run fuel c₁ env argument with
        | some (w, c₂, z) =>
          match seval run fuel c₂ (.pair w closed) body with
          | some (v, c₃, y) => some (v, c₃, u + z + y)
          | none => none
        | none => none
      | _ => none
    | .case scrutinee table =>
      match seval run fuel c env scrutinee with
      | some (.con tag fields, c₁, u) =>
        match table.select tag with
        | some branch =>
          match seval run fuel c₁ (fields.extend env) branch with
          | some (v, c₂, z) => some (v, c₂, u + z)
          | none => none
        | none => none
      | _ => none
    | _ => none

/-- every computed shared run is a derivation. -/
theorem seval_sound (run : Runtime) :
    ∀ fuel c env expr v c' n, seval run fuel c env expr = some (v, c', n) →
      Shared run c env expr c' n v := by
  intro fuel
  induction fuel with
  | zero => intro c env expr v c' n found; simp [seval] at found
  | succ fuel ih =>
      intro c env expr v c' n found
      cases expr with
      | var index =>
          simp [seval] at found
          obtain ⟨w, looked, rfl, rfl, rfl⟩ := found
          exact .var looked
      | lam body => simp [seval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .lam
      | unit => simp [seval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .unit
      | nil => simp [seval] at found; obtain ⟨rfl, rfl, rfl⟩ := found; exact .nil
      | pair head tail =>
          simp only [seval] at found
          split at found
          · rename_i a b d first
            split at found
            · rename_i x y z second
              cases found
              exact .pair (ih _ _ _ _ _ _ first) (ih _ _ _ _ _ _ second)
            · cases found
          · cases found
      | con tag fields =>
          simp only [seval] at found
          split at found
          · rename_i a b d first
            cases found
            exact .con (ih _ _ _ _ _ _ first)
          · cases found
      | glob name =>
          simp only [seval] at found
          split at found
          · rename_i value cached
            cases found
            exact .hit cached
          · rename_i missing
            split at found
            · rename_i body defined
              split at found
              · rename_i a b d first
                cases found
                exact .miss missing defined (ih _ _ _ _ _ _ first)
              · cases found
            · cases found
      | app function argument =>
          simp only [seval] at found
          split at found
          · rename_i closed body a b first
            split at found
            · rename_i w d e second
              split at found
              · rename_i x y z third
                cases found
                exact .app (ih _ _ _ _ _ _ first) (ih _ _ _ _ _ _ second)
                  (ih _ _ _ _ _ _ third)
              · cases found
            · cases found
          · cases found
      | case scrutinee table =>
          simp only [seval] at found
          split at found
          · rename_i tag fields a b first
            split at found
            · rename_i branch chosen
              split at found
              · rename_i x y z second
                cases found
                exact .caseCon (ih _ _ _ _ _ _ first) chosen (ih _ _ _ _ _ _ second)
              · cases found
            · cases found
          · cases found
      | lit => simp [seval] at found
      | letE => simp [seval] at found
      | jay => simp [seval] at found
      | alt => simp [seval] at found
      | dflt => simp [seval] at found
      | noalt => simp [seval] at found
      | prim => simp [seval] at found
      | hprim => simp [seval] at found
      | trap => simp [seval] at found

end LambdaP
