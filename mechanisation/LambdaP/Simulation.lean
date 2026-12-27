/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-27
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

/-- the contribution of one global reference to each block. -/
def blockWeight (block : Nat → Nat) (name : Name) : Nat → Nat
  | index => match name with
    | .part p => if block p = index then 1 else 0
    | _ => 0

/-- strict evaluation with a separate unfolding count for each block. -/
inductive BlockCounted (run : Runtime) (block : Nat → Nat) :
    Val → Expr → Nat → (Nat → Nat) → Val → Prop where
  | var {env index value} : env.look index = some value →
      BlockCounted run block env (.var index) 0 (fun _ => 0) value
  | lam {env body} : BlockCounted run block env (.lam body) 0 (fun _ => 0) (.clos env body)
  | lit {env value} : BlockCounted run block env (.lit value) 0 (fun _ => 0) (.lit value)
  | unit {env} : BlockCounted run block env .unit 0 (fun _ => 0) .erased
  | nil {env} : BlockCounted run block env .nil 0 (fun _ => 0) .nil
  | pair {env head tail s₁ c₁ v₁ s₂ c₂ v₂} :
      BlockCounted run block env head s₁ c₁ v₁ → BlockCounted run block env tail s₂ c₂ v₂ →
      BlockCounted run block env (.pair head tail) (s₁ + s₂) (fun b => c₁ b + c₂ b) (.pair v₁ v₂)
  | con {env tag fields s c v} : BlockCounted run block env fields s c v →
      BlockCounted run block env (.con tag fields) s c (.con tag v)
  | glob {env name body s c v} : run.globals name = some body →
      BlockCounted run block .nil body s c v →
      BlockCounted run block env (.glob name) (s + 1) (fun b => c b + blockWeight block name b) v
  | app {env function argument closed body s₁ c₁ s₂ c₂ w s₃ c₃ v} :
      BlockCounted run block env function s₁ c₁ (.clos closed body) →
      BlockCounted run block env argument s₂ c₂ w →
      BlockCounted run block (.pair w closed) body s₃ c₃ v →
      BlockCounted run block env (.app function argument) (s₁ + s₂ + s₃ + 1)
        (fun b => c₁ b + c₂ b + c₃ b) v
  | letE {env bound body s₁ c₁ w s₂ c₂ v} :
      BlockCounted run block env bound s₁ c₁ w →
      BlockCounted run block (.pair w env) body s₂ c₂ v →
      BlockCounted run block env (.letE bound body) (s₁ + s₂) (fun b => c₁ b + c₂ b) v
  | caseCon {env scrutinee table tag fields branch s₁ c₁ s₂ c₂ v} :
      BlockCounted run block env scrutinee s₁ c₁ (.con tag fields) →
      table.select tag = some branch → BlockCounted run block (fields.extend env) branch s₂ c₂ v →
      BlockCounted run block env (.case scrutinee table) (s₁ + s₂ + 1) (fun b => c₁ b + c₂ b) v
  | caseLit {env scrutinee table value branch s₁ c₁ s₂ c₂ v} :
      BlockCounted run block env scrutinee s₁ c₁ (.lit value) →
      table.select value = some branch → BlockCounted run block env branch s₂ c₂ v →
      BlockCounted run block env (.case scrutinee table) (s₁ + s₂ + 1) (fun b => c₁ b + c₂ b) v
  | jay {env base s c v} : BlockCounted run block env base s c v →
      BlockCounted run block env (.jay base) (s + 1) c v
  | prim {env operation arguments s c v w} : BlockCounted run block env arguments s c v →
      Ground v → run.delta operation v = some w →
      BlockCounted run block env (.prim operation arguments) (s + 1) c w
  | hprim {env operation arguments s₁ c₁ w s₂ c₂ v} :
      BlockCounted run block env arguments s₁ c₁ w →
      BlockCounted run block (w.bindAll .nil) (run.higher operation) s₂ c₂ v →
      BlockCounted run block env (.hprim operation arguments) (s₁ + s₂ + 1) (fun b => c₁ b + c₂ b) v

/-- a global contributes at most its ordinary unfolding weight. -/
theorem blockWeight_le (block : Nat → Nat) (name : Name) (index : Nat) :
    blockWeight block name index ≤ name.weight := by
  cases name <;> simp [blockWeight, Name.weight]
  split <;> omega

/-- every unshared run has block counts, each bounded by its total unfoldings. -/
theorem Eval.blockCounted {run env expr steps unfoldings value} (block : Nat → Nat)
    (evaluation : Eval run env expr steps unfoldings value) :
    ∃ counts, BlockCounted run block env expr steps counts value ∧
      ∀ index, counts index ≤ unfoldings := by
  induction evaluation with
  | var found => exact ⟨_, .var found, fun _ => Nat.le_refl _⟩
  | lam => exact ⟨_, .lam, fun _ => Nat.le_refl _⟩
  | lit => exact ⟨_, .lit, fun _ => Nat.le_refl _⟩
  | unit => exact ⟨_, .unit, fun _ => Nat.le_refl _⟩
  | nil => exact ⟨_, .nil, fun _ => Nat.le_refl _⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨_, a, ha⟩ := ih₁
    obtain ⟨_, b, hb⟩ := ih₂
    exact ⟨_, .pair a b, fun i => Nat.add_le_add (ha i) (hb i)⟩
  | con _ ih => obtain ⟨_, a, ha⟩ := ih; exact ⟨_, .con a, ha⟩
  | @glob env name body s u v found _ ih =>
    obtain ⟨_, a, ha⟩ := ih
    exact ⟨_, .glob found a, fun i => Nat.add_le_add (ha i) (blockWeight_le block name i)⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, a, ha⟩ := ih₁
    obtain ⟨_, b, hb⟩ := ih₂
    obtain ⟨_, c, hc⟩ := ih₃
    exact ⟨_, .app a b c, fun i => Nat.add_le_add (Nat.add_le_add (ha i) (hb i)) (hc i)⟩
  | letE _ _ ih₁ ih₂ =>
    obtain ⟨_, a, ha⟩ := ih₁
    obtain ⟨_, b, hb⟩ := ih₂
    exact ⟨_, .letE a b, fun i => Nat.add_le_add (ha i) (hb i)⟩
  | caseCon _ chosen _ ih₁ ih₂ =>
    obtain ⟨_, a, ha⟩ := ih₁
    obtain ⟨_, b, hb⟩ := ih₂
    exact ⟨_, .caseCon a chosen b, fun i => Nat.add_le_add (ha i) (hb i)⟩
  | caseLit _ chosen _ ih₁ ih₂ =>
    obtain ⟨_, a, ha⟩ := ih₁
    obtain ⟨_, b, hb⟩ := ih₂
    exact ⟨_, .caseLit a chosen b, fun i => Nat.add_le_add (ha i) (hb i)⟩
  | jay _ ih => obtain ⟨_, a, ha⟩ := ih; exact ⟨_, .jay a, ha⟩
  | prim _ ground found ih => obtain ⟨_, a, ha⟩ := ih; exact ⟨_, .prim a ground found, ha⟩
  | hprim _ _ ih₁ ih₂ =>
    obtain ⟨_, a, ha⟩ := ih₁
    obtain ⟨_, b, hb⟩ := ih₂
    exact ⟨_, .hprim a b, fun i => Nat.add_le_add (ha i) (hb i)⟩

/-- a block-counted run is an ordinary run with some total unfolding count. -/
theorem BlockCounted.eval {run block env expr steps counts value}
    (evaluation : BlockCounted run block env expr steps counts value) :
    ∃ unfoldings, Eval run env expr steps unfoldings value := by
  induction evaluation with
  | var found => exact ⟨_, .var found⟩
  | lam => exact ⟨_, .lam⟩
  | lit => exact ⟨_, .lit⟩
  | unit => exact ⟨_, .unit⟩
  | nil => exact ⟨_, .nil⟩
  | pair _ _ ih₁ ih₂ => obtain ⟨_, a⟩ := ih₁; obtain ⟨_, b⟩ := ih₂; exact ⟨_, .pair a b⟩
  | con _ ih => obtain ⟨_, a⟩ := ih; exact ⟨_, .con a⟩
  | glob found _ ih => obtain ⟨_, a⟩ := ih; exact ⟨_, .glob found a⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, a⟩ := ih₁; obtain ⟨_, b⟩ := ih₂; obtain ⟨_, c⟩ := ih₃
    exact ⟨_, .app a b c⟩
  | letE _ _ ih₁ ih₂ => obtain ⟨_, a⟩ := ih₁; obtain ⟨_, b⟩ := ih₂; exact ⟨_, .letE a b⟩
  | caseCon _ chosen _ ih₁ ih₂ =>
    obtain ⟨_, a⟩ := ih₁; obtain ⟨_, b⟩ := ih₂; exact ⟨_, .caseCon a chosen b⟩
  | caseLit _ chosen _ ih₁ ih₂ =>
    obtain ⟨_, a⟩ := ih₁; obtain ⟨_, b⟩ := ih₂; exact ⟨_, .caseLit a chosen b⟩
  | jay _ ih => obtain ⟨_, a⟩ := ih; exact ⟨_, .jay a⟩
  | prim _ ground found ih => obtain ⟨_, a⟩ := ih; exact ⟨_, .prim a ground found⟩
  | hprim _ _ ih₁ ih₂ => obtain ⟨_, a⟩ := ih₁; obtain ⟨_, b⟩ := ih₂; exact ⟨_, .hprim a b⟩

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
inductive DepthRel (block k h : Nat → Nat) : Expr → Expr → Prop where
  | part {p j} : h (block p) ≤ j → j ≤ k (block p) → DepthRel block k h (.glob (.part p)) (.glob (.aux p j))
  | total {d} : DepthRel block k h (.glob (.total d)) (.glob (.total d))
  | aux {p j} : DepthRel block k h (.glob (.aux p j)) (.glob (.aux p j))
  | var {index} : DepthRel block k h (.var index) (.var index)
  | lam {body body'} : DepthRel block k h body body' → DepthRel block k h (.lam body) (.lam body')
  | app {f f' a a'} : DepthRel block k h f f' → DepthRel block k h a a' → DepthRel block k h (.app f a) (.app f' a')
  | letE {e e' b b'} : DepthRel block k h e e' → DepthRel block k h b b' → DepthRel block k h (.letE e b) (.letE e' b')
  | nil : DepthRel block k h .nil .nil
  | pair {a a' b b'} : DepthRel block k h a a' → DepthRel block k h b b' → DepthRel block k h (.pair a b) (.pair a' b')
  | con {tag f f'} : DepthRel block k h f f' → DepthRel block k h (.con tag f) (.con tag f')
  | case {s s' t t'} : DepthRel block k h s s' → DepthRel block k h t t' → DepthRel block k h (.case s t) (.case s' t')
  | alt {tag b b' r r'} :
      DepthRel block k h b b' → DepthRel block k h r r' → DepthRel block k h (.alt tag b r) (.alt tag b' r')
  | dflt {b b'} : DepthRel block k h b b' → DepthRel block k h (.dflt b) (.dflt b')
  | noalt : DepthRel block k h .noalt .noalt
  | lit {value} : DepthRel block k h (.lit value) (.lit value)
  | jay {b b'} : DepthRel block k h b b' → DepthRel block k h (.jay b) (.jay b')
  | unit : DepthRel block k h .unit .unit
  | prim {op a a'} : DepthRel block k h a a' → DepthRel block k h (.prim op a) (.prim op a')
  | hprim {op a a'} : DepthRel block k h a a' → DepthRel block k h (.hprim op a) (.hprim op a')
  | trap : DepthRel block k h .trap .trap

/-- the same relation on values and environments. -/
inductive DepthValRel (block k h : Nat → Nat) : Val → Val → Prop where
  | clos {env env' body body'} :
      DepthValRel block k h env env' → DepthRel block k h body body' →
      DepthValRel block k h (.clos env body) (.clos env' body')
  | con {tag f f'} : DepthValRel block k h f f' → DepthValRel block k h (.con tag f) (.con tag f')
  | nil : DepthValRel block k h .nil .nil
  | pair {a a' b b'} : DepthValRel block k h a a' → DepthValRel block k h b b' → DepthValRel block k h (.pair a b) (.pair a' b')
  | lit {value} : DepthValRel block k h (.lit value) (.lit value)
  | erased : DepthValRel block k h .erased .erased

/-- fact F1 on syntax: the relation only weakens as the residual depth drops. -/
theorem DepthRel.weaken {block k h h' e e'} (lower : ∀ b, h' b ≤ h b) (related : DepthRel block k h e e') :
    DepthRel block k h' e e' := by
  induction related with
  | part low high => exact .part (Nat.le_trans (lower _) low) high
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
theorem DepthValRel.weaken {block k h h' v v'} (lower : ∀ b, h' b ≤ h b) (related : DepthValRel block k h v v') :
    DepthValRel block k h' v v' := by
  induction related with
  | clos _ body ih => exact .clos ih (body.weaken lower)
  | con _ ih => exact .con ih
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | lit => exact .lit
  | erased => exact .erased

/-- fact F2: a ground value is related only to itself. -/
theorem DepthValRel.ground {block k h v v'} (ground : Ground v) (related : DepthValRel block k h v v') :
    v' = v := by
  induction related with
  | clos => cases ground
  | con _ ih => cases ground with | con a => rw [ih a]
  | nil => rfl
  | pair _ _ a b => cases ground with | pair x y => rw [a x, b y]
  | lit => rfl
  | erased => rfl

/-- every ground value is related to itself. -/
theorem DepthValRel.refl_ground {block k h v} (ground : Ground v) : DepthValRel block k h v v := by
  induction ground with
  | lit => exact .lit
  | erased => exact .erased
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ ih => exact .con ih

/-- fact F3: unrolling at depths between `h` and `k` stays in the relation. -/
theorem DepthRel.unroll {block k h} {depth : Nat → Nat} (bounded : ∀ p, h (block p) ≤ depth p ∧ depth p ≤ k (block p))
    (e : Expr) : DepthRel block k h e (e.unroll depth) := by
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
theorem DepthRel.refl_pure {block k h} {e : Expr} (clean : e.Pure) : DepthRel block k h e e := by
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
theorem DepthValRel.look {block k h env env'} (related : DepthValRel block k h env env') :
    ∀ {index value}, env.look index = some value →
      ∃ value', env'.look index = some value' ∧ DepthValRel block k h value value' := by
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
theorem DepthValRel.extend {block k h fields fields' env env'} (bound : DepthValRel block k h fields fields')
    (outer : DepthValRel block k h env env') : DepthValRel block k h (fields.extend env) (fields'.extend env') := by
  induction bound with
  | pair head _ _ ihTail => exact .pair head ihTail
  | clos => exact outer
  | con => exact outer
  | nil => exact outer
  | lit => exact outer
  | erased => exact outer

/-- binding the members of related tuples preserves related environments. -/
theorem DepthValRel.bindAll {block k h w w'} (bound : DepthValRel block k h w w') :
    ∀ {env env'}, DepthValRel block k h env env' → DepthValRel block k h (w.bindAll env) (w'.bindAll env') := by
  induction bound with
  | pair head _ _ ihTail => exact fun outer => ihTail (.pair head outer)
  | _ => exact fun outer => outer

/-- related branch tables select related branches. -/
theorem DepthRel.select {block k h table table'} (related : DepthRel block k h table table') :
    ∀ {tag branch}, table.select tag = some branch →
      ∃ branch', table'.select tag = some branch' ∧ DepthRel block k h branch branch' := by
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

/-- the depths read by a block body at an auxiliary level. -/
def Program.vectorLower (program : Program) (depth : Nat → Nat) (p j : Nat) : Nat → Nat :=
  fun q => if program.block q = program.block p then j else depth (program.block q)

/-- the runtime of a block-dependent presentation. -/
def Program.vectorTarget (program : Program) (depth : Nat → Nat) (floor : Bool) : Runtime where
  globals
    | .total d => (program.totals d).map (Expr.unroll fun p => depth (program.block p))
    | .part _ => none
    | .aux p 0 => if floor then none else (program.witnesses p).map
        (Expr.unroll fun q => depth (program.block q))
    | .aux p (j + 1) => if j + 1 ≤ depth (program.block p) then
        (program.bodies p).map (Expr.unroll (program.vectorLower depth p j)) else none
  delta := program.delta
  higher := program.higher

/-- **simulation with step counts.** a source run using at most `h` partial
unfoldings is followed by a run of any related expression over the unrolled
program, at the same cost, without touching a depth-zero global. -/
theorem simulation_blocks {program : Program} (formed : program.WellFormed) {k env e s u v}
    (run : BlockCounted program.source program.block env e s u v) :
    ∀ {h env' e'}, (∀ b, u b ≤ h b) → (∀ b, h b ≤ k b) → DepthRel program.block k h e e' → DepthValRel program.block k h env env' →
      ∃ v', Eval (program.vectorTarget k true) env' e' s 0 v' ∧ DepthValRel program.block k (fun b => h b - u b) v v' := by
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
          obtain ⟨w₁, run₁, rel₁⟩ := ihHead (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) top relHead envs
          obtain ⟨w₂, run₂, rel₂⟩ := ihTail (h := fun b => h b - u₁ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
            (relTail.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)) (envs.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega))
          exact ⟨_, .pair run₁ run₂,
            .pair (rel₁.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)) (rel₂.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega))⟩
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
          have own := bound (program.block p)
          simp only [blockWeight, ite_true] at own
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have body_found : program.bodies p = some body := found
          have target_found : (program.vectorTarget k true).globals (.aux p (j' + 1)) =
              some (body.unroll (program.vectorLower k p j')) := by
            simp [Program.vectorTarget, high, body_found]
          have related_body : DepthRel program.block k (fun b => h b - blockWeight program.block (.part p) b) body (body.unroll (program.vectorLower k p j')) := by
            refine DepthRel.unroll (fun q => ?_) body
            unfold Program.vectorLower
            have upper := top (program.block q)
            by_cases eq : program.block q = program.block p
            · simp [eq, blockWeight]; omega
            · simp [eq, Ne.symm eq, blockWeight]; omega
          obtain ⟨w, run, rel⟩ := ih (h := fun b => h b - blockWeight program.block (.part p) b) (env' := .nil) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
            (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) related_body .nil
          refine ⟨w, ?_, rel.weaken (by intro b; simp [blockWeight]; omega)⟩
          exact .glob (name := .aux p (j' + 1)) target_found run
      | @total d =>
          simp only [blockWeight, Nat.add_zero] at bound ⊢
          have body_found : program.totals d = some body := found
          have target_found : (program.vectorTarget k true).globals (.total d) =
              some (body.unroll fun p => k (program.block p)) := by
            simp [Program.vectorTarget, body_found]
          obtain ⟨w, run, rel⟩ := ih (h := h) (env' := .nil) bound top
            (DepthRel.unroll (fun p => ⟨top (program.block p), Nat.le_refl _⟩) body) .nil
          exact ⟨w, .glob (name := .total d) target_found run, rel⟩
      | aux => exact nomatch found
  | @app env function argument closed body s₁ u₁ s₂ u₂ w s₃ u₃ v _ _ _ ihF ihA ihB =>
      intro h env' e' bound top related envs
      cases related with
      | app relF relA =>
          obtain ⟨f', runF, relClos⟩ := ihF (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) top relF envs
          cases relClos with
          | clos relEnv relBody =>
              obtain ⟨a', runA, relArg⟩ := ihA (h := fun b => h b - u₁ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
                (relA.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)) (envs.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega))
              obtain ⟨b', runB, relRes⟩ := ihB (h := fun b => h b - u₁ b - u₂ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
                (relBody.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega))
                (.pair relArg (relEnv.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)))
              exact ⟨b', .app runF runA runB, relRes.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)⟩
  | @letE env boundExpr body s₁ u₁ w s₂ u₂ v _ _ ihBound ihBody =>
      intro h env' e' bound top related envs
      cases related with
      | letE relBound relBody =>
          obtain ⟨w', runBound, rel⟩ := ihBound (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) top relBound envs
          obtain ⟨b', runBody, relRes⟩ := ihBody (h := fun b => h b - u₁ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
            (relBody.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)) (.pair rel (envs.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)))
          exact ⟨b', .letE runBound runBody, relRes.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)⟩
  | @caseCon env scrutinee table tag fields branch s₁ u₁ s₂ u₂ v _ chosen _ ihS ihB =>
      intro h env' e' bound top related envs
      cases related with
      | case relS relT =>
          obtain ⟨c', runS, relCon⟩ := ihS (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) top relS envs
          cases relCon with
          | con relFields =>
              obtain ⟨branch', chosen', relBranch⟩ := relT.select chosen
              obtain ⟨b', runB, relRes⟩ := ihB (h := fun b => h b - u₁ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
                (relBranch.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega))
                (relFields.extend (envs.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)))
              exact ⟨b', .caseCon runS chosen' runB, relRes.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)⟩
  | @caseLit env scrutinee table value branch s₁ u₁ s₂ u₂ v _ chosen _ ihS ihB =>
      intro h env' e' bound top related envs
      cases related with
      | case relS relT =>
          obtain ⟨c', runS, relLit⟩ := ihS (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) top relS envs
          cases relLit
          obtain ⟨branch', chosen', relBranch⟩ := relT.select chosen
          obtain ⟨b', runB, relRes⟩ := ihB (h := fun b => h b - u₁ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
            (relBranch.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)) (envs.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega))
          exact ⟨b', .caseLit runS chosen' runB, relRes.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)⟩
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
            DepthValRel.refl_ground (formed.grounded _ _ _ table)⟩
  | @hprim env operation arguments s₁ u₁ w s₂ u₂ v _ _ ihA ihB =>
      intro h env' e' bound top related envs
      cases related with
      | hprim args =>
          obtain ⟨a', runA, relA⟩ := ihA (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) top args envs
          obtain ⟨b', runB, relB⟩ := ihB (h := fun b => h b - u₁ b) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega) (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)
            (DepthRel.refl_pure (formed.clean operation)) (relA.bindAll .nil)
          exact ⟨b', .hprim runA runB, relB.weaken (by intro b; have hb := bound b; have ht := top b; simp only at hb ht ⊢; omega)⟩


/-- constant depths make the block numbering irrelevant to expressions. -/
theorem DepthRel.changeBlock {first second : Nat → Nat} {k h : Nat} {e e' : Expr}
    (related : DepthRel first (fun _ => k) (fun _ => h) e e') :
    DepthRel second (fun _ => k) (fun _ => h) e e' := by
  induction related with
  | part low high => exact .part low high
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

/-- constant depths make the block numbering irrelevant to values. -/
theorem DepthValRel.changeBlock {first second : Nat → Nat} {k h : Nat} {v v' : Val}
    (related : DepthValRel first (fun _ => k) (fun _ => h) v v') :
    DepthValRel second (fun _ => k) (fun _ => h) v v' := by
  induction related with
  | clos _ body ih => exact .clos ih body.changeBlock
  | con _ ih => exact .con ih
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | lit => exact .lit
  | erased => exact .erased

/-- the scalar expression relation is the constant-depth instance. -/
abbrev Rel (k h : Nat) : Expr → Expr → Prop :=
  DepthRel (fun _ => 0) (fun _ => k) (fun _ => h)

/-- the scalar value relation is the constant-depth instance. -/
abbrev ValRel (k h : Nat) : Val → Val → Prop :=
  DepthValRel (fun _ => 0) (fun _ => k) (fun _ => h)

/-- scalar residual depths may be weakened. -/
theorem Rel.weaken {k h h' e e'} (lower : h' ≤ h) (related : Rel k h e e') :
    Rel k h' e e' := DepthRel.weaken (fun _ => lower) related

/-- scalar value residual depths may be weakened. -/
theorem ValRel.weaken {k h h' v v'} (lower : h' ≤ h) (related : ValRel k h v v') :
    ValRel k h' v v' := DepthValRel.weaken (fun _ => lower) related

/-- a related ground value is unchanged. -/
theorem ValRel.ground {k h v v'} (ground : Ground v) (related : ValRel k h v v') : v' = v :=
  DepthValRel.ground ground related

/-- every ground value is related to itself. -/
theorem ValRel.refl_ground {k h v} (ground : Ground v) : ValRel k h v v :=
  DepthValRel.refl_ground ground

/-- bounded scalar unrollings are related to their source expressions. -/
theorem Rel.unroll {k h} {depth : Nat → Nat} (bounded : ∀ p, h ≤ depth p ∧ depth p ≤ k)
    (e : Expr) : Rel k h e (e.unroll depth) := DepthRel.unroll bounded e

/-- pure expressions are related to themselves. -/
theorem Rel.refl_pure {k h} {e : Expr} (clean : e.Pure) : Rel k h e e :=
  DepthRel.refl_pure clean

/-- related environments give related lookups. -/
theorem ValRel.look {k h env env'} (related : ValRel k h env env') :
    ∀ {index value}, env.look index = some value →
      ∃ value', env'.look index = some value' ∧ ValRel k h value value' := DepthValRel.look related

/-- extending related environments keeps them related. -/
theorem ValRel.extend {k h fields fields' env env'} (bound : ValRel k h fields fields')
    (outer : ValRel k h env env') : ValRel k h (fields.extend env) (fields'.extend env') :=
  DepthValRel.extend bound outer

/-- binding related tuples keeps environments related. -/
theorem ValRel.bindAll {k h w w'} (bound : ValRel k h w w') :
    ∀ {env env'}, ValRel k h env env' → ValRel k h (w.bindAll env) (w'.bindAll env') :=
  DepthValRel.bindAll bound

/-- related tables select related branches. -/
theorem Rel.select {k h table table'} (related : Rel k h table table') :
    ∀ {tag branch}, table.select tag = some branch →
      ∃ branch', table'.select tag = some branch' ∧ Rel k h branch branch' := DepthRel.select related

/-- the scalar simulation follows from the block-counted simulation. -/
theorem simulation {program : Program} (formed : program.WellFormed) {k env e s u v}
    (run : Eval program.source env e s u v) :
    ∀ {h env' e'}, u ≤ h → h ≤ k → Rel k h e e' → ValRel k h env env' →
      ∃ v', Eval (program.target k true) env' e' s 0 v' ∧ ValRel k (h - u) v v' := by
  intro h env' e' bound top related envs
  obtain ⟨counts, counted, countBound⟩ := run.blockCounted program.block
  obtain ⟨v', evaluation, result⟩ := simulation_blocks formed counted
    (h := fun _ => h) (k := fun _ => k)
    (fun b => Nat.le_trans (countBound b) bound) (fun _ => top)
    related.changeBlock envs.changeBlock
  have weaker := result.weaken (h' := fun _ => h - u) (fun b => Nat.sub_le_sub_left (countBound b) h)
  exact ⟨v', evaluation, weaker.changeBlock⟩

/-- removing the depth-zero globals only removes runs. -/
theorem Eval.vectorRestore {program : Program} {k env e s u v}
    (run : Eval (program.vectorTarget k true) env e s u v) :
    Eval (program.vectorTarget k false) env e s u v := by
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

/-- removing scalar depth-zero globals only removes runs. -/
theorem Eval.restore {program : Program} {k env e s u v}
    (run : Eval (program.target k true) env e s u v) :
    Eval (program.target k false) env e s u v := by
  exact Eval.vectorRestore (k := fun _ => k) run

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