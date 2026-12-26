/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-24
-/
import LambdaP.Basic

/-!
# the simulation with step counts

the paper's lemma: a run with `u` partial unfoldings is followed, step for
step and at equal cost, by the run over the unrolled program at any depth
`k ≥ u`, and the unrolled run never reaches a depth-zero auxiliary global.
-/

namespace LambdaP

/-- the data of one signature, as far as running it is concerned. `block`
assigns each partial constant to its mutual block. -/
structure Program where
  totals : Nat → Option Expr
  bodies : Nat → Option Expr
  witnesses : Nat → Option Expr
  block : Nat → Nat
  delta : Nat → Val → Option Val
  higher : Nat → Expr

/-- renames each partial reference `p` to its auxiliary global at depth
`depth p`. -/
def Expr.unroll (depth : Nat → Nat) : Expr → Expr
  | .var index => .var index
  | .glob (.part p) => .glob (.aux p (depth p))
  | .glob name => .glob name
  | .lam body => .lam (body.unroll depth)
  | .app function argument => .app (function.unroll depth) (argument.unroll depth)
  | .letE bound body => .letE (bound.unroll depth) (body.unroll depth)
  | .nil => .nil
  | .pair head tail => .pair (head.unroll depth) (tail.unroll depth)
  | .con tag fields => .con tag (fields.unroll depth)
  | .case scrutinee table => .case (scrutinee.unroll depth) (table.unroll depth)
  | .alt tag branch rest => .alt tag (branch.unroll depth) (rest.unroll depth)
  | .dflt branch => .dflt (branch.unroll depth)
  | .noalt => .noalt
  | .lit value => .lit value
  | .jay base => .jay (base.unroll depth)
  | .unit => .unit
  | .prim operation arguments => .prim operation (arguments.unroll depth)
  | .hprim operation arguments => .hprim operation (arguments.unroll depth)
  | .trap => .trap

/-- expressions which mention no partial constant. -/
def Expr.Pure : Expr → Prop
  | .glob (.part _) => False
  | .lam body => body.Pure
  | .app function argument => function.Pure ∧ argument.Pure
  | .letE bound body => bound.Pure ∧ body.Pure
  | .pair head tail => head.Pure ∧ tail.Pure
  | .con _ fields => fields.Pure
  | .case scrutinee table => scrutinee.Pure ∧ table.Pure
  | .alt _ branch rest => branch.Pure ∧ rest.Pure
  | .dflt branch => branch.Pure
  | .jay base => base.Pure
  | .prim _ arguments => arguments.Pure
  | .hprim _ arguments => arguments.Pure
  | _ => True

/-- the two side conditions on primitive tables: they consume and produce
ground values, and higher-order bodies mention no partial constant. -/
structure Program.WellFormed (program : Program) : Prop where
  grounded : ∀ operation input output,
    program.delta operation input = some output → Ground output
  clean : ∀ operation, (program.higher operation).Pure

/-- the runtime environment of the original signature. -/
def Program.source (program : Program) : Runtime where
  globals
    | .total d => program.totals d
    | .part p => program.bodies p
    | .aux _ _ => none
  delta := program.delta
  higher := program.higher

/-- the depth at which the body of `p`, unrolled to depth `j + 1`, refers to
`q`: one less for its own block, the full depth for an earlier block. -/
def Program.lower (program : Program) (k p j : Nat) : Nat → Nat :=
  fun q => if program.block q = program.block p then j else k

/-- the runtime environment of the depth-`k` presentation. `floor` removes the
depth-zero globals, to state that a run never reaches them. -/
def Program.target (program : Program) (k : Nat) (floor : Bool) : Runtime where
  globals
    | .total d => (program.totals d).map (Expr.unroll fun _ => k)
    | .part _ => none
    | .aux p 0 =>
        if floor then none else (program.witnesses p).map (Expr.unroll fun _ => k)
    | .aux p (j + 1) =>
        if j + 1 ≤ k then (program.bodies p).map (Expr.unroll (program.lower k p j))
        else none
  delta := program.delta
  higher := program.higher

/-- relates source syntax to unrolled syntax at residual depth `h`. -/
inductive Rel (k h : Nat) : Expr → Expr → Prop where
  | part {p j} : h ≤ j → j ≤ k → Rel k h (.glob (.part p)) (.glob (.aux p j))
  | total {d} : Rel k h (.glob (.total d)) (.glob (.total d))
  | aux {p j} : Rel k h (.glob (.aux p j)) (.glob (.aux p j))
  | var {index} : Rel k h (.var index) (.var index)
  | lam {body body'} : Rel k h body body' → Rel k h (.lam body) (.lam body')
  | app {f f' a a'} : Rel k h f f' → Rel k h a a' → Rel k h (.app f a) (.app f' a')
  | letE {e e' b b'} : Rel k h e e' → Rel k h b b' → Rel k h (.letE e b) (.letE e' b')
  | nil : Rel k h .nil .nil
  | pair {a a' b b'} : Rel k h a a' → Rel k h b b' → Rel k h (.pair a b) (.pair a' b')
  | con {tag f f'} : Rel k h f f' → Rel k h (.con tag f) (.con tag f')
  | case {s s' t t'} : Rel k h s s' → Rel k h t t' → Rel k h (.case s t) (.case s' t')
  | alt {tag b b' r r'} :
      Rel k h b b' → Rel k h r r' → Rel k h (.alt tag b r) (.alt tag b' r')
  | dflt {b b'} : Rel k h b b' → Rel k h (.dflt b) (.dflt b')
  | noalt : Rel k h .noalt .noalt
  | lit {value} : Rel k h (.lit value) (.lit value)
  | jay {b b'} : Rel k h b b' → Rel k h (.jay b) (.jay b')
  | unit : Rel k h .unit .unit
  | prim {op a a'} : Rel k h a a' → Rel k h (.prim op a) (.prim op a')
  | hprim {op a a'} : Rel k h a a' → Rel k h (.hprim op a) (.hprim op a')
  | trap : Rel k h .trap .trap

/-- the same relation on values and environments. -/
inductive ValRel (k h : Nat) : Val → Val → Prop where
  | clos {env env' body body'} :
      ValRel k h env env' → Rel k h body body' →
      ValRel k h (.clos env body) (.clos env' body')
  | con {tag f f'} : ValRel k h f f' → ValRel k h (.con tag f) (.con tag f')
  | nil : ValRel k h .nil .nil
  | pair {a a' b b'} : ValRel k h a a' → ValRel k h b b' → ValRel k h (.pair a b) (.pair a' b')
  | lit {value} : ValRel k h (.lit value) (.lit value)
  | erased : ValRel k h .erased .erased

/-- fact F1 on syntax: the relation only weakens as the residual depth drops. -/
theorem Rel.weaken {k h h' e e'} (lower : h' ≤ h) (related : Rel k h e e') :
    Rel k h' e e' := by
  induction related with
  | part low high => exact .part (Nat.le_trans lower low) high
  | total => exact .total
  | aux => exact .aux
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ a b => exact .app a b
  | letE _ _ a b => exact .letE a b
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ ih => exact .con ih
  | case _ _ a b => exact .case a b
  | alt _ _ a b => exact .alt a b
  | dflt _ ih => exact .dflt ih
  | noalt => exact .noalt
  | lit => exact .lit
  | jay _ ih => exact .jay ih
  | unit => exact .unit
  | prim _ ih => exact .prim ih
  | hprim _ ih => exact .hprim ih
  | trap => exact .trap

/-- fact F1 on values. -/
theorem ValRel.weaken {k h h' v v'} (lower : h' ≤ h) (related : ValRel k h v v') :
    ValRel k h' v v' := by
  induction related with
  | clos _ body ih => exact .clos ih (body.weaken lower)
  | con _ ih => exact .con ih
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | lit => exact .lit
  | erased => exact .erased

/-- fact F2: a ground value is related only to itself. -/
theorem ValRel.ground {k h v v'} (ground : Ground v) (related : ValRel k h v v') :
    v' = v := by
  induction related with
  | clos => cases ground
  | con _ ih => cases ground with | con a => rw [ih a]
  | nil => rfl
  | pair _ _ a b => cases ground with | pair x y => rw [a x, b y]
  | lit => rfl
  | erased => rfl

/-- every ground value is related to itself. -/
theorem ValRel.refl_ground {k h v} (ground : Ground v) : ValRel k h v v := by
  induction ground with
  | lit => exact .lit
  | erased => exact .erased
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ ih => exact .con ih

/-- fact F3: unrolling at depths between `h` and `k` stays in the relation. -/
theorem Rel.unroll {k h} {depth : Nat → Nat} (bounded : ∀ p, h ≤ depth p ∧ depth p ≤ k)
    (e : Expr) : Rel k h e (e.unroll depth) := by
  induction e with
  | var => exact .var
  | glob name =>
      cases name with
      | total => exact .total
      | part p => exact .part (bounded p).1 (bounded p).2
      | aux => exact .aux
  | lam _ ih => exact .lam ih
  | app _ _ a b => exact .app a b
  | letE _ _ a b => exact .letE a b
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ _ ih => exact .con ih
  | case _ _ a b => exact .case a b
  | alt _ _ _ a b => exact .alt a b
  | dflt _ ih => exact .dflt ih
  | noalt => exact .noalt
  | lit => exact .lit
  | jay _ ih => exact .jay ih
  | unit => exact .unit
  | prim _ _ ih => exact .prim ih
  | hprim _ _ ih => exact .hprim ih
  | trap => exact .trap

/-- an expression without partial references is related to itself at every
residual depth. -/
theorem Rel.refl_pure {k h} {e : Expr} (clean : e.Pure) : Rel k h e e := by
  induction e with
  | var => exact .var
  | glob name =>
      cases name with
      | total => exact .total
      | part => exact clean.elim
      | aux => exact .aux
  | lam _ ih => exact .lam (ih clean)
  | app _ _ a b => exact .app (a clean.1) (b clean.2)
  | letE _ _ a b => exact .letE (a clean.1) (b clean.2)
  | nil => exact .nil
  | pair _ _ a b => exact .pair (a clean.1) (b clean.2)
  | con _ _ ih => exact .con (ih clean)
  | case _ _ a b => exact .case (a clean.1) (b clean.2)
  | alt _ _ _ a b => exact .alt (a clean.1) (b clean.2)
  | dflt _ ih => exact .dflt (ih clean)
  | noalt => exact .noalt
  | lit => exact .lit
  | jay _ ih => exact .jay (ih clean)
  | unit => exact .unit
  | prim _ _ ih => exact .prim (ih clean)
  | hprim _ _ ih => exact .hprim (ih clean)
  | trap => exact .trap

/-- related environments give related lookups. -/
theorem ValRel.look {k h env env'} (related : ValRel k h env env') :
    ∀ {index value}, env.look index = some value →
      ∃ value', env'.look index = some value' ∧ ValRel k h value value' := by
  induction related with
  | pair head _ _ ihTail =>
      intro index value found
      cases index with
      | zero => cases found; exact ⟨_, rfl, head⟩
      | succ n => exact ihTail found
  | clos => intro index value found; cases found
  | con => intro index value found; cases found
  | nil => intro index value found; cases found
  | lit => intro index value found; cases found
  | erased => intro index value found; cases found

/-- binding related fields preserves related environments. -/
theorem ValRel.extend {k h fields fields' env env'} (bound : ValRel k h fields fields')
    (outer : ValRel k h env env') : ValRel k h (fields.extend env) (fields'.extend env') := by
  induction bound with
  | pair head _ _ ihTail => exact .pair head ihTail
  | clos => exact outer
  | con => exact outer
  | nil => exact outer
  | lit => exact outer
  | erased => exact outer

/-- binding the members of related tuples preserves related environments. -/
theorem ValRel.bindAll {k h w w'} (bound : ValRel k h w w') :
    ∀ {env env'}, ValRel k h env env' → ValRel k h (w.bindAll env) (w'.bindAll env') := by
  induction bound with
  | pair head _ _ ihTail => exact fun outer => ihTail (.pair head outer)
  | _ => exact fun outer => outer

/-- related branch tables select related branches. -/
theorem Rel.select {k h table table'} (related : Rel k h table table') :
    ∀ {tag branch}, table.select tag = some branch →
      ∃ branch', table'.select tag = some branch' ∧ Rel k h branch branch' := by
  induction related with
  | @alt entry b b' r r' chosen _ _ ihRest =>
      intro tag branch found
      by_cases same : entry = tag
      · simp [Expr.select, same] at found
        subst found
        exact ⟨b', by simp [Expr.select, same], chosen⟩
      · simp [Expr.select, same] at found
        obtain ⟨branch', found', rel⟩ := ihRest found
        exact ⟨branch', by simp [Expr.select, same, found'], rel⟩
  | dflt chosen =>
      intro tag branch found
      cases found
      exact ⟨_, rfl, chosen⟩
  | _ => intro tag branch found; cases found

/-- **simulation with step counts.** a source run using at most `h` partial
unfoldings is followed by a run of any related expression over the unrolled
program, at the same cost, without touching a depth-zero global. -/
theorem simulation {program : Program} (formed : program.WellFormed) {k env e s u v}
    (run : Eval program.source env e s u v) :
    ∀ {h env' e'}, u ≤ h → h ≤ k → Rel k h e e' → ValRel k h env env' →
      ∃ v', Eval (program.target k true) env' e' s 0 v' ∧ ValRel k (h - u) v v' := by
  induction run with
  | var found =>
      intro h env' e' _ _ related envs
      cases related
      obtain ⟨value', found', rel⟩ := envs.look found
      exact ⟨value', .var found', rel⟩
  | lam =>
      intro h env' e' _ _ related envs
      cases related with
      | lam body => exact ⟨_, .lam, .clos envs body⟩
  | lit =>
      intro h env' e' _ _ related _
      cases related
      exact ⟨_, .lit, .lit⟩
  | unit =>
      intro h env' e' _ _ related _
      cases related
      exact ⟨_, .unit, .erased⟩
  | nil =>
      intro h env' e' _ _ related _
      cases related
      exact ⟨_, .nil, .nil⟩
  | @pair env head tail s₁ u₁ v₁ s₂ u₂ v₂ _ _ ihHead ihTail =>
      intro h env' e' bound top related envs
      cases related with
      | pair relHead relTail =>
          obtain ⟨w₁, run₁, rel₁⟩ := ihHead (by omega) top relHead envs
          obtain ⟨w₂, run₂, rel₂⟩ := ihTail (h := h - u₁) (by omega) (by omega)
            (relTail.weaken (by omega)) (envs.weaken (by omega))
          exact ⟨_, .pair run₁ run₂,
            .pair (rel₁.weaken (by omega)) (rel₂.weaken (by omega))⟩
  | con _ ih =>
      intro h env' e' bound top related envs
      cases related with
      | con fields =>
          obtain ⟨w, run, rel⟩ := ih bound top fields envs
          exact ⟨_, .con run, .con rel⟩
  | @glob env name body s u v found _ ih =>
      intro h env' e' bound top related envs
      cases related with
      | @part p j low high =>
          simp only [Name.weight] at bound
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have body_found : program.bodies p = some body := found
          have target_found : (program.target k true).globals (.aux p (j' + 1)) =
              some (body.unroll (program.lower k p j')) := by
            simp [Program.target, high, body_found]
          have related_body : Rel k (h - 1) body (body.unroll (program.lower k p j')) := by
            refine Rel.unroll (fun q => ?_) body
            unfold Program.lower
            split <;> omega
          obtain ⟨w, run, rel⟩ := ih (h := h - 1) (env' := .nil) (by omega)
            (by omega) related_body .nil
          refine ⟨w, ?_, rel.weaken (by simp [Name.weight]; omega)⟩
          exact .glob (name := .aux p (j' + 1)) target_found run
      | @total d =>
          simp only [Name.weight, Nat.add_zero] at bound ⊢
          have body_found : program.totals d = some body := found
          have target_found : (program.target k true).globals (.total d) =
              some (body.unroll fun _ => k) := by
            simp [Program.target, body_found]
          obtain ⟨w, run, rel⟩ := ih (h := h) (env' := .nil) bound top
            (Rel.unroll (fun _ => ⟨top, Nat.le_refl k⟩) body) .nil
          exact ⟨w, .glob (name := .total d) target_found run, rel⟩
      | aux => exact nomatch found
  | @app env function argument closed body s₁ u₁ s₂ u₂ w s₃ u₃ v _ _ _ ihF ihA ihB =>
      intro h env' e' bound top related envs
      cases related with
      | app relF relA =>
          obtain ⟨f', runF, relClos⟩ := ihF (by omega) top relF envs
          cases relClos with
          | clos relEnv relBody =>
              obtain ⟨a', runA, relArg⟩ := ihA (h := h - u₁) (by omega) (by omega)
                (relA.weaken (by omega)) (envs.weaken (by omega))
              obtain ⟨b', runB, relRes⟩ := ihB (h := h - u₁ - u₂) (by omega) (by omega)
                (relBody.weaken (by omega))
                (.pair relArg (relEnv.weaken (by omega)))
              exact ⟨b', .app runF runA runB, relRes.weaken (by omega)⟩
  | @letE env boundExpr body s₁ u₁ w s₂ u₂ v _ _ ihBound ihBody =>
      intro h env' e' bound top related envs
      cases related with
      | letE relBound relBody =>
          obtain ⟨w', runBound, rel⟩ := ihBound (by omega) top relBound envs
          obtain ⟨b', runBody, relRes⟩ := ihBody (h := h - u₁) (by omega) (by omega)
            (relBody.weaken (by omega)) (.pair rel (envs.weaken (by omega)))
          exact ⟨b', .letE runBound runBody, relRes.weaken (by omega)⟩
  | @caseCon env scrutinee table tag fields branch s₁ u₁ s₂ u₂ v _ chosen _ ihS ihB =>
      intro h env' e' bound top related envs
      cases related with
      | case relS relT =>
          obtain ⟨c', runS, relCon⟩ := ihS (by omega) top relS envs
          cases relCon with
          | con relFields =>
              obtain ⟨branch', chosen', relBranch⟩ := relT.select chosen
              obtain ⟨b', runB, relRes⟩ := ihB (h := h - u₁) (by omega) (by omega)
                (relBranch.weaken (by omega))
                (relFields.extend (envs.weaken (by omega)))
              exact ⟨b', .caseCon runS chosen' runB, relRes.weaken (by omega)⟩
  | @caseLit env scrutinee table value branch s₁ u₁ s₂ u₂ v _ chosen _ ihS ihB =>
      intro h env' e' bound top related envs
      cases related with
      | case relS relT =>
          obtain ⟨c', runS, relLit⟩ := ihS (by omega) top relS envs
          cases relLit
          obtain ⟨branch', chosen', relBranch⟩ := relT.select chosen
          obtain ⟨b', runB, relRes⟩ := ihB (h := h - u₁) (by omega) (by omega)
            (relBranch.weaken (by omega)) (envs.weaken (by omega))
          exact ⟨b', .caseLit runS chosen' runB, relRes.weaken (by omega)⟩
  | jay _ ih =>
      intro h env' e' bound top related envs
      cases related with
      | jay base =>
          obtain ⟨w, run, rel⟩ := ih bound top base envs
          exact ⟨w, .jay run, rel⟩
  | @prim env operation arguments s u v w _ ground table ih =>
      intro h env' e' bound top related envs
      cases related with
      | prim args =>
          obtain ⟨a', run, rel⟩ := ih bound top args envs
          have same : a' = v := rel.ground ground
          subst same
          exact ⟨w, .prim run ground table,
            ValRel.refl_ground (formed.grounded _ _ _ table)⟩
  | @hprim env operation arguments s₁ u₁ w s₂ u₂ v _ _ ihA ihB =>
      intro h env' e' bound top related envs
      cases related with
      | hprim args =>
          obtain ⟨a', runA, relA⟩ := ihA (by omega) top args envs
          obtain ⟨b', runB, relB⟩ := ihB (h := h - u₁) (by omega) (by omega)
            (Rel.refl_pure (formed.clean operation)) (relA.bindAll .nil)
          exact ⟨b', .hprim runA runB, relB.weaken (by omega)⟩

/-- removing the depth-zero globals only removes runs. -/
theorem Eval.restore {program : Program} {k env e s u v}
    (run : Eval (program.target k true) env e s u v) :
    Eval (program.target k false) env e s u v := by
  induction run with
  | var found => exact .var found
  | lam => exact .lam
  | lit => exact .lit
  | unit => exact .unit
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ ih => exact .con ih
  | @glob env name body s u v found _ ih =>
      refine .glob (name := name) ?_ ih
      cases name with
      | total => exact found
      | part => exact nomatch found
      | aux p j =>
          cases j with
          | zero => exact nomatch found
          | succ => exact found
  | app _ _ _ a b c => exact .app a b c
  | letE _ _ a b => exact .letE a b
  | caseCon _ chosen _ a b => exact .caseCon a chosen b
  | caseLit _ chosen _ a b => exact .caseLit a chosen b
  | jay _ ih => exact .jay ih
  | prim _ ground table ih => exact .prim ih ground table
  | hprim _ _ a b => exact .hprim a b

/-- the paper's statement: a closed run with a ground result is reproduced,
result and cost, by every unrolling at least as deep as its unfolding count. -/
theorem simulation_ground {program : Program} (formed : program.WellFormed) {k e s u v}
    (run : Eval program.source .nil e s u v) (deep : u ≤ k) (ground : Ground v) :
    Eval (program.target k false) .nil (e.unroll fun _ => k) s 0 v := by
  obtain ⟨v', run', related⟩ := simulation formed run (h := k) deep (Nat.le_refl k)
    (Rel.unroll (fun _ => ⟨Nat.le_refl k, Nat.le_refl k⟩) e) .nil
  have same : v' = v := related.ground ground
  subst same
  exact run'.restore

end LambdaP
