/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-27
-/

import LambdaP.Simulation
import LambdaP.Stages.Presentation

/-!
# the simulation with step counts for a stratified signature

the simulation over the erased language is proved in `Simulation.lean` for a table of bodies and
witnesses whose auxiliary globals have names of their own. here the table is read from a stratified
signature, and the auxiliary globals are the total constants of the presentation. evaluation does
not depend on the choice of names, so the simulation holds for the runtime environment of the
presentation.
-/

set_option autoImplicit false

namespace LambdaP

/-- changes every global name of a value. -/
def Val.mapNames (ν : Name → Name) : Val → Val
  | .clos env b => .clos (env.mapNames ν) (b.mapNames ν)
  | .con t f => .con t (f.mapNames ν)
  | .nil => .nil
  | .pair a b => .pair (a.mapNames ν) (b.mapNames ν)
  | .lit v => .lit v
  | .erased => .erased

variable {ν : Name → Name} {R R' : Runtime}

/-- a ground value has no names. -/
theorem Ground.mapNames {v : Val} (h : Ground v) : v.mapNames ν = v := by
  induction h <;> simp only [Val.mapNames, *]

/-- a renamed environment gives the renamed value. -/
theorem Val.look_mapNames (env : Val) (i : Nat) :
    (env.mapNames ν).look i = (env.look i).map (Val.mapNames ν) := by
  induction env generalizing i with
  | pair a b _ ih => cases i with
    | zero => rfl
    | succ i => exact ih i
  | _ => rfl

/-- renaming an environment extended by fields. -/
theorem Val.extend_mapNames (fields env : Val) :
    (fields.extend env).mapNames ν = (fields.mapNames ν).extend (env.mapNames ν) := by
  induction fields with
  | pair a b _ ih => simp only [Val.extend, Val.mapNames, ih]
  | _ => rfl

/-- renaming an environment extended by the members of a tuple. -/
theorem Val.bindAll_mapNames (w env : Val) :
    (w.bindAll env).mapNames ν = (w.mapNames ν).bindAll (env.mapNames ν) := by
  induction w generalizing env with
  | pair a b _ ih => exact ih (.pair a env)
  | _ => rfl

/-- a renamed table selects the renamed branch. -/
theorem Expr.select_mapNames (table : Expr) (t : Nat) :
    (table.mapNames ν).select t = (table.select t).map (Expr.mapNames ν) := by
  induction table with
  | alt u b r _ ih =>
    simp only [Expr.mapNames, Expr.select]
    split
    · rfl
    · exact ih
  | _ => rfl

/-- a runtime environment which contains the renamed bodies of another one. -/
structure Carries (ν : Name → Name) (R R' : Runtime) : Prop where
  globals : ∀ {n b}, R.globals n = some b → R'.globals (ν n) = some (b.mapNames ν)
  weight : ∀ {n b}, R.globals n = some b → (ν n).weight = n.weight
  delta : ∀ {o v w}, R.delta o v = some w → R'.delta o v = some w ∧ Ground w
  higher : ∀ o, R'.higher o = (R.higher o).mapNames ν

/-- **evaluation does not depend on the names of the globals.** the steps and the unfoldings are
the same. -/
theorem Eval.mapNames (h : Carries ν R R') {env : Val} {e : Expr} {s u : Nat} {v : Val}
    (d : Eval R env e s u v) :
    Eval R' (env.mapNames ν) (e.mapNames ν) s u (v.mapNames ν) := by
  induction d with
  | var found => exact .var (by rw [Val.look_mapNames, found]; rfl)
  | lam => exact .lam
  | lit => exact .lit
  | unit => exact .unit
  | nil => exact .nil
  | pair _ _ a b => exact .pair a b
  | con _ a => exact .con a
  | glob found _ ih =>
    rw [← h.weight found]
    exact .glob (h.globals found) ih
  | app _ _ _ f a b => exact .app f a b
  | letE _ _ a b => exact .letE a b
  | caseCon _ chosen _ a b =>
    refine .caseCon a ?_ (Val.extend_mapNames _ _ ▸ b)
    rw [Expr.select_mapNames, chosen]; rfl
  | caseLit _ chosen _ a b =>
    refine .caseLit a ?_ b
    rw [Expr.select_mapNames, chosen]; rfl
  | jay _ a => exact .jay a
  | prim _ ground found a =>
    obtain ⟨found', out⟩ := h.delta found
    rw [ground.mapNames] at a
    rw [out.mapNames]
    exact .prim a ground found'
  | hprim _ _ a b =>
    rw [Val.bindAll_mapNames] at b
    exact .hprim a (h.higher _ ▸ b)

/-- a run counts at most as many partial unfoldings as steps. -/
theorem Eval.unfoldings_le {env : Val} {e : Expr} {s u : Nat} {v : Val}
    (d : Eval R env e s u v) : u ≤ s := by
  induction d with
  | @glob _ name _ _ _ _ _ _ ih =>
    have : name.weight ≤ 1 := by cases name <;> simp [Name.weight]
    omega
  | _ => omega

namespace Full.Stages

open LambdaP.Full.PlainExamples

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {B : Base} {r : Stages}
  {aux : Nat → Nat → Nat} {k : Nat}

/-- the runtime data of a signature in the form used by the simulation. -/
def erasedTable (B : Base) (r : Stages) : LambdaP.Program where
  totals n := (machine B r).globals (.total n)
  bodies p := partialCode B r p
  witnesses p := witnessCode B r p
  block p := blockOf r p
  delta := B.tables
  higher := B.program.entry

/-- its source environment is the environment of the signature. -/
theorem erasedTable_source (B : Base) (r : Stages) : (erasedTable B r).source = machine B r := by
  simp only [LambdaP.Program.source, erasedTable, machine]
  congr 1

/-- a name which is not partial is kept, and a partial name is replaced. -/
def withoutPartials : Name → Name
  | .part _ => .total 0
  | n => n

/-- an expression whose names are kept mentions no partial constant. -/
theorem pure_of_names {e : Expr} (h : e.mapNames withoutPartials = e) : e.Pure := by
  induction e <;> simp only [Expr.mapNames, Expr.lam.injEq, Expr.app.injEq, Expr.letE.injEq,
    Expr.pair.injEq, Expr.con.injEq, Expr.case.injEq, Expr.alt.injEq, Expr.dflt.injEq,
    Expr.jay.injEq, Expr.prim.injEq, Expr.hprim.injEq, Expr.glob.injEq, true_and] at h
  case glob n => cases n <;> first | trivial | cases h
  all_goals simp_all only [Expr.Pure, and_self, forall_const]

/-- the body of a higher-order primitive of a formed base mentions no partial constant. -/
theorem Base.Formed.clean (h : B.Formed) (g : Nat) : (B.program.entry g).Pure :=
  pure_of_names (h.pure.entry_mapNames (fun _ _ => rfl) (fun _ => rfl) g)

/-- the runtime tables of a formed base answer with ground values, and the bodies of its
higher-order primitives mention no partial constant. -/
theorem Base.Formed.grounded (h : B.Formed) (r : Stages) : (erasedTable B r).WellFormed where
  grounded o v w found := by
    obtain ⟨_, _, _, _, _, _, out⟩ := h.tables o v w found
    exact out.closed.2
  clean := h.clean

/-- **the runtime environment of the presentation**, with the same tables of primitives. -/
def presentedMachine (B : Base) (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) : Runtime :=
  (present B aux k r).machine B.tables

/-- the names of the auxiliary globals of the simulation, as constants of the presentation. -/
def auxiliaryName (aux : Nat → Nat → Nat) : Name → Name := placeName aux fun _ => 0

/-- replacing partial names by auxiliary names of chosen depths, in two steps. -/
theorem unroll_mapNames (depth : Nat → Nat) (e : Expr) :
    (e.unroll depth).mapNames (auxiliaryName aux) = e.mapNames (placeName aux depth) := by
  induction e
  case glob n => cases n <;> rfl
  all_goals simp only [Expr.unroll, Expr.mapNames, *]

/-- a partial constant with code is declared. -/
theorem partialCode_known {p : Nat} {c : Expr} (h : partialCode B r p = some c) :
    (opaques r p).isSome := by
  induction r with
  | nil => cases h
  | cons st r ih =>
    cases st with
    | partials M =>
      simp only [partialCode] at h
      simp only [opaques, Option.isSome_or, Bool.or_eq_true]
      cases e : member M p with
      | some d => exact .inl rfl
      | none => rw [e] at h; exact .inr (ih h)
    | _ => exact ih h

/-- a partial constant with code for its witness is declared. -/
theorem witnessCode_known {p : Nat} {c : Expr} (h : witnessCode B r p = some c) :
    (opaques r p).isSome := by
  induction r with
  | nil => cases h
  | cons st r ih =>
    cases st with
    | partials M =>
      simp only [witnessCode] at h
      simp only [opaques, Option.isSome_or, Bool.or_eq_true]
      cases e : member M p with
      | some d => exact .inl rfl
      | none => rw [e] at h; exact .inr (ih h)
    | _ => exact ih h

/-- a constant with total code is a total constant. -/
theorem bodies_known {K : Calculus} (wf : WellFormed K B r) {g : Nat}
    {c : Expr} (h : (load B r).bodies g = some c) : ((load B r).sig.definitions g).isSome := by
  have base : ∀ {P : Program}, Pure P → ∀ {g c}, P.bodies g = some c →
      (P.sig.definitions g).isSome := by
    intro P pure
    induction pure with
    | empty => intro _ _ no; cases no
    | family _ _ _ ih | operation _ _ _ ih | higher _ _ _ _ _ _ ih => exact ih
    | define _ _ _ _ _ ih =>
      intro g c h
      simp only [Signature.define, insertAt] at h ⊢
      split
      · rfl
      · rename_i ne
        rw [ite_eq_right ne] at h
        exact ih h
    | @block P Bl F types _ _ ih =>
      intro g c h
      rw [← Program.addBlock_total] at h ⊢
      rcases P.addBlock_cases (B := Bl) (F := F) totalName types (g := g) with
        ⟨j, M, m, rfl⟩ | ⟨old, same⟩
      · rw [(P.addBlock_new totalName Bl types m).1]; rfl
      · rw [(P.addBlock_old totalName types old).2] at h
        rw [same]
        exact ih h
  induction wf generalizing c with
  | base formed => exact base formed.pure h
  | total _ _ _ _ ih =>
    simp only [load, Program.addTotal, Signature.define, insertAt] at h ⊢
    split
    · rfl
    · rename_i ne
      rw [ite_eq_right ne] at h
      exact ih h
  | @block r Bl types F _ found _ ih =>
    rw [load_block found] at h ⊢
    rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨old, same⟩
    · rw [((load B r).addBlock_new (runtimeName r) Bl types m).1]; rfl
    · rw [((load B r).addBlock_old (runtimeName r) types old).2] at h
      rw [same]
      exact ih h
  | partials _ _ _ _ _ _ ih | fact _ _ _ _ _ ih => exact ih h

namespace Vector

variable {k β : Nat → Nat}

/-- the erased program with a fixed numbering of partial blocks. -/
def erasedTable (B : Base) (r : Stages) (β : Nat → Nat) : LambdaP.Program :=
  { Stages.erasedTable B r with block := β }
/-- the runtime of the block-dependent presentation. -/
def presentedMachine (B : Base) (aux : Nat → Nat → Nat) (k β : Nat → Nat) (r : Stages) : Runtime :=
  (present B aux k β r).machine B.tables
/-- the recursors of the presentation are those of the signature. -/
theorem recursor_presented (h : Presented run B aux k β r) (n : Nat) :
    (present B aux k β r).recursor n = (load B r).recursor n := by
  unfold Program.recursor
  rw [h.defines.tables.1, (load_tables B r).1]

/-- **the runtime environment of the presentation** has the bodies given by the equations of the
paper: the auxiliary target of the simulation, with the auxiliary names of the presentation. -/
theorem Presented.square (h : Presented run B aux k β r) (wf : WellFormed (stratified run) B r) :
    Carries (auxiliaryName aux) ((erasedTable B r β).vectorTarget k false)
      (presentedMachine B aux k β r) where
  globals {n b} found := by
    have even : ∀ g, (presentedMachine B aux k β r).globals (totalName g) =
        (present B aux k β r).bodies g := fun g => by
      simp [presentedMachine, Program.machine, totalName]
    cases n with
    | total n =>
      simp only [LambdaP.Program.vectorTarget, erasedTable, Stages.erasedTable, machine, Option.map_eq_some_iff] at found
      obtain ⟨c, hc, rfl⟩ := found
      rw [unroll_mapNames]
      by_cases e : n % 2 = 0
      · rw [ite_eq_left e] at hc
        have total := h.total _ (bodies_known wf hc)
        rw [hc] at total
        simp only [auxiliaryName, placeName, presentedMachine, Program.machine, ite_eq_left e]
        exact total
      · rw [ite_eq_right e] at hc
        simp only [auxiliaryName, placeName, presentedMachine, Program.machine, ite_eq_right e]
        rw [recursor_presented h, hc]
        congr 1
        unfold Program.recursor at hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
        obtain ⟨F, _, M, _, e⟩ := hc
        cases e
        exact (recBody_mapNames (fun _ _ => rfl) _ _ _ _).symm
    | part p => cases found
    | aux p j =>
      show (presentedMachine B aux k β r).globals (totalName (aux p j)) = _
      rw [even]
      cases j with
      | zero =>
        simp only [LambdaP.Program.vectorTarget, erasedTable, Stages.erasedTable, Bool.false_eq_true, ite_false,
          Option.map_eq_some_iff] at found
        obtain ⟨c, hc, rfl⟩ := found
        rw [h.witness p (witnessCode_known hc), hc, unroll_mapNames]
        rfl
      | succ j =>
        simp only [LambdaP.Program.vectorTarget, erasedTable, Stages.erasedTable] at found
        change (if j + 1 ≤ k (β p) then
          (partialCode B r p).map (Expr.unroll (stepDepth k β p j)) else none) = some b at found
        by_cases le : j + 1 ≤ k (β p)
        · simp only [ite_eq_left le, Option.map_eq_some_iff] at found
          obtain ⟨c, hc, rfl⟩ := found
          rw [h.body p j (partialCode_known hc) le, hc, unroll_mapNames]
          rfl
        · simp [le] at found
  weight {n b} found := by
    cases n with
    | part p => cases found
    | _ => rfl
  delta {o v w} found := ⟨found, by
    obtain ⟨_, _, _, _, _, _, out⟩ := wf.formed.tables o v w found
    exact out.closed.2⟩
  higher g :=
    (h.extension.entry wf.formed.pure g).trans
      (wf.formed.pure.entry_mapNames (fun _ _ => rfl) (fun _ => rfl) g).symm


/-- the source runtime does not depend on the block numbering. -/
theorem erasedTable_source (B : Base) (r : Stages) (β : Nat → Nat) :
    (erasedTable B r β).source = machine B r := Stages.erasedTable_source B r

/-- a counted source run is simulated at each block's chosen depth. -/
theorem simulation_erased (formed : B.Formed) {e : Expr} {s : Nat} {counts : Nat → Nat} {v : Val}
    (d : BlockCounted (machine B r) β .nil e s counts v) (deep : ∀ i, counts i ≤ k i) :
    ∃ w, DepthValRel β k (fun i => k i - counts i) v w ∧
      Eval ((erasedTable B r β).vectorTarget k true) .nil
        (e.unroll fun p => k (β p)) s 0 w ∧ (Ground v → w = v) := by
  rw [← erasedTable_source B r β] at d
  have valid : (erasedTable B r β).WellFormed :=
    ⟨(formed.grounded r).grounded, (formed.grounded r).clean⟩
  obtain ⟨w, run, related⟩ := LambdaP.simulation_blocks valid d deep (fun _ => Nat.le_refl _)
    (DepthRel.unroll (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) e) .nil
  exact ⟨w, related, run, related.ground⟩

/-- the source run is reproduced in the typed presentation at the same cost. -/
theorem Presented.simulation (h : Presented run B aux k β r) (wf : WellFormed (stratified run) B r)
    {e : Expr} {s : Nat} {counts : Nat → Nat} {v : Val}
    (d : BlockCounted (machine B r) β .nil e s counts v) (deep : ∀ i, counts i ≤ k i) :
    ∃ w, DepthValRel β k (fun i => k i - counts i) v w ∧
      Eval ((erasedTable B r β).vectorTarget k true) .nil (e.unroll fun p => k (β p)) s 0 w ∧
      Eval (presentedMachine B aux k β r) .nil (e.mapNames (placeName aux fun p => k (β p))) s 0
        (w.mapNames (auxiliaryName aux)) := by
  obtain ⟨w, related, translated, _⟩ := simulation_erased wf.formed d deep
  refine ⟨w, related, translated, ?_⟩
  have out := translated.vectorRestore.mapNames (h.square wf)
  rwa [unroll_mapNames] at out

/-- a ground source result is reproduced in the presentation. -/
theorem Presented.simulation_ground (h : Presented run B aux k β r)
    (wf : WellFormed (stratified run) B r) {e : Expr} {s : Nat} {counts : Nat → Nat} {v : Val}
    (d : BlockCounted (machine B r) β .nil e s counts v) (deep : ∀ i, counts i ≤ k i)
    (ground : Ground v) :
    Eval (presentedMachine B aux k β r) .nil (e.mapNames (placeName aux fun p => k (β p))) s 0 v := by
  obtain ⟨w, related, _, out⟩ := h.simulation wf d deep
  rw [related.ground ground, ground.mapNames] at out
  exact out


end Vector

/-- the recursors of the presentation are those of the signature. -/
theorem recursor_presented (h : Presented run B aux k r) (n : Nat) :
    (present B aux k r).recursor n = (load B r).recursor n := Vector.recursor_presented h n


/-- **the runtime environment of the presentation** has the bodies given by the equations of the
paper: the auxiliary target of the simulation, with the auxiliary names of the presentation. -/
theorem Presented.square (h : Presented run B aux k r) (wf : WellFormed (stratified run) B r) :
    Carries (auxiliaryName aux) ((erasedTable B r).target k false)
      (presentedMachine B aux k r) := Vector.Presented.square h wf


/-- **the simulation before any run fact is interpreted.** the translated environment is given by
the equations of the paper alone. it needs the ground tables of the base and no typing of the
stages. a ground value is reproduced. -/
theorem simulation_erased (formed : B.Formed) {e : Expr} {s u : Nat} {v : Val}
    (d : Eval (machine B r) .nil e s u v) (deep : u ≤ k) :
    ∃ w, ValRel k (k - u) v w ∧
      Eval ((erasedTable B r).target k true) .nil (e.unroll fun _ => k) s 0 w ∧
      (Ground v → w = v) := by
  rw [← erasedTable_source] at d
  obtain ⟨w, d', related⟩ := LambdaP.simulation (formed.grounded r) d deep (Nat.le_refl k)
    (Rel.unroll (fun _ => ⟨Nat.le_refl k, Nat.le_refl k⟩) e) .nil
  exact ⟨w, related, d', related.ground⟩

/-- **the simulation with step counts.** a run of closed source code with `u` partial unfoldings
is followed by a run of the translated code over the presentation at every depth `k ≥ u`, in the
same number of steps and with no partial unfolding. the values are related at the residual depth
`k - u`. the first run of the conclusion is over the environment without the auxiliary globals of
depth zero, so none of them is unfolded. -/
theorem Presented.simulation (h : Presented run B aux k r) (wf : WellFormed (stratified run) B r)
    {e : Expr} {s u : Nat} {v : Val} (d : Eval (machine B r) .nil e s u v) (deep : u ≤ k) :
    ∃ w, ValRel k (k - u) v w ∧
      Eval ((erasedTable B r).target k true) .nil (e.unroll fun _ => k) s 0 w ∧
      Eval (presentedMachine B aux k r) .nil (e.mapNames (placeName aux fun _ => k)) s 0
        (w.mapNames (auxiliaryName aux)) := by
  obtain ⟨w, related, d', _⟩ := simulation_erased wf.formed d deep
  refine ⟨w, related, d', ?_⟩
  have out := d'.restore.mapNames (h.square wf)
  rwa [unroll_mapNames] at out

/-- **a ground value is reproduced**, with the same number of steps. -/
theorem Presented.simulation_ground (h : Presented run B aux k r)
    (wf : WellFormed (stratified run) B r) {e : Expr} {s u : Nat} {v : Val}
    (d : Eval (machine B r) .nil e s u v) (deep : u ≤ k) (ground : Ground v) :
    Eval (presentedMachine B aux k r) .nil (e.mapNames (placeName aux fun _ => k)) s 0 v := by
  obtain ⟨w, related, _, out⟩ := h.simulation wf d deep
  rw [related.ground ground, ground.mapNames] at out
  exact out

end Full.Stages

end LambdaP