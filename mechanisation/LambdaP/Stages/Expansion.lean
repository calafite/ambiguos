/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-27
-/

import LambdaP.Stages.Presentation

/-!
# expanding the auxiliary globals

the presentation has the constants `p_0, ..., p_k`, and the interpretation by unrolling has closed
terms in their place. replacing `p_j` by the unrolling of `p` at depth `j` turns the translation by
auxiliary globals into the interpretation, and it preserves every judgement of the presentation. so
a run fact which is settled in the presentation is justified in the interpretation.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

variable {run : Runtime → Expr → Nat → Nat → Val → Prop} {K : Calculus} {B : Base} {r : Stages}
  {M : List Partial} {aux : Nat → Nat → Nat} {k : Nat} {ε : Closing}

/-- a total constant of a well-formed signature is not partial. -/
theorem WellFormed.disjoint (h : WellFormed K B r) {g : Nat}
    (total : ((load B r).sig.definitions g).isSome) : opaques r g = none := by
  induction h with
  | base => rfl
  | @total r g' A t _ fresh _ _ ih =>
    by_cases e : g = g'
    · subst e; exact fresh.2
    · exact ih (by simpa [load, Program.addTotal, Signature.define, insertAt, e] using total)
  | @block r Bl types F _ found check ih =>
    rw [load_block found] at total
    rcases (load B r).addBlock_cases (B := Bl) (F := F) (runtimeName r) types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨_, same⟩
    · exact (check j M m).1.2
    · exact ih (same ▸ total)
  | @partials r M _ _ fresh _ _ _ ih =>
    simp only [opaques, ih total, Option.or_none]
    exact fresh_member fresh (.inl total)
  | fact _ _ _ _ _ ih => exact ih total

/-- the interpretation supplies closed terms. -/
theorem WellFormed.unrolling_closed (h : WellFormed K B r) (depth : Nat → Nat) :
    (unrolling depth r).Closed := by
  induction h with
  | base => exact ⟨fun _ => trivial, fun _ => by simp [unrolling, Tm.Scoped]⟩
  | total _ _ _ _ ih | block _ _ _ ih | fact _ _ _ _ _ ih => exact ih
  | @partials r M _ _ _ check bodies _ ih =>
    refine ⟨fun g => ?_, ih.fact⟩
    simp only [unrolling, Closing.extend]
    split
    · exact unroll_scoped ih (fun d m => (check d m).2.scoped) (fun d m => (bodies d m).scoped) _ _
    · exact ih.name g

/-- the target of a prefix is a part of the target of a signature. -/
theorem Unrolled.grows {st : Stage} {depth : Nat → Nat} (h : Unrolled run B depth r)
    (wf : WellFormed (stratified run) B (st :: r)) :
    Extends (target B depth r).sig (target B depth (st :: r)).sig := by
  cases wf with
  | total _ fresh _ _ => exact .define _ _ (h.domain _ fresh.1)
  | @block _ Bl types F wf found check =>
    rw [target_block found]
    refine ⟨fun f => ?_, fun f => ?_, fun {g d} f => ?_, fun f => ?_⟩
    · rw [((target B depth r).addBlock_tables _ _ F _).1]; exact f
    · rw [((target B depth r).addBlock_tables _ _ F _).2]; exact f
    · refine ((target B depth r).addBlock_old (B := Bl.close (unrolling depth r)) totalName _
        fun j M m e => ?_).1.trans f
      have none := h.domain _ (check j M m).1.1
      rw [show g = Bl.first + j from e, none] at f
      cases f
    · rw [(target B depth r).addBlock_operations _ _ F _]; exact f
  | partials | fact => exact .refl _

namespace Vector

variable {k β : Nat → Nat}

/-- the interpretation with one depth for every block. -/
abbrev uniform (k : Nat → Nat) : Stages → Closing := unrolling fun n => k (n + 1)

/-- the target of the interpretation with one depth for every block. -/
abbrev uniformTarget (B : Base) (k : Nat → Nat) : Stages → Program := target B fun n => k (n + 1)

/-- the unrolling of a constant at a depth, over the interpretation of the prefix of its block. -/
def unrollAt (k : Nat → Nat) : Stages → Nat → Nat → Tm
  | [], p, _ => .const p
  | .partials M :: r, p, j =>
    if (member M p).isSome then unroll (uniform k r) M j p else unrollAt k r p j
  | _ :: r, p, j => unrollAt k r p j

/-- the interpretation of a partial constant is its unrolling at the chosen depth. -/
theorem uniform_name {g : Nat} (wf : WellFormed K B r) (numbered : Numbered β r)
    (known : (opaques r g).isSome) :
    (uniform k r).name g = unrollAt k r g (k (β g)) := by
  induction wf with
  | base => cases known
  | total wf fresh check ok ih => exact ih (numbered.tail (.total wf fresh check ok)) known
  | block wf found check ih => exact ih (numbered.tail (.block wf found check)) known
  | fact wf typed cb ok success ih => exact ih (numbered.tail (.fact wf typed cb ok success)) known
  | @partials r M wf nodup fresh check bodies ok ih =>
    have whole := WellFormed.partials wf nodup fresh check bodies ok
    simp only [uniform, unrolling, Closing.extend, unrollAt]
    split
    · rename_i here
      rw [numbered.blockMember here]
    · rename_i none
      exact ih (numbered.tail whole) (by simpa [opaques, Option.isSome_or, none] using known)

/-- a closing which expands the auxiliary constants of a signature and keeps its other names. -/
structure Expanding (B : Base) (aux : Nat → Nat → Nat) (k : Nat → Nat) (r : Stages) (ε : Closing) :
    Prop where
  other : ∀ g, Known B r g → opaques r g = none → ε.name g = .const g
  constant : ∀ p j, (opaques r p).isSome → ε.name (aux p j) = unrollAt k r p j
  fact : ∀ i, ε.fact i = reflTrue

/-- an expansion of a signature is an expansion of its prefix. -/
theorem Expanding.tail {st : Stage} (h : Expanding B aux k (st :: r) ε)
    (wf : WellFormed K B (st :: r)) : Expanding B aux k r ε := by
  cases wf with
  | total wf fresh check ok =>
    exact ⟨fun g known => h.other g ((WellFormed.total wf fresh check ok).known_cons known),
      h.constant, h.fact⟩
  | block wf found check =>
    exact ⟨fun g known => h.other g ((WellFormed.block wf found check).known_cons known),
      h.constant, h.fact⟩
  | fact wf typed cb ok success => exact ⟨h.other, h.constant, h.fact⟩
  | partials wf nodup fresh check bodies ok =>
    have whole := WellFormed.partials wf nodup fresh check bodies ok
    refine ⟨fun g known none => h.other g (whole.known_cons known) ?_, fun p j known => ?_, h.fact⟩
    · simp only [opaques, none, Option.or_none]
      exact fresh_member fresh known
    · have out := h.constant p j (by simp [opaques, Option.isSome_or, known])
      simpa only [unrollAt, fresh_member fresh (.inr known), Option.isSome_none, Bool.false_eq_true,
        ite_false] using out

/-- **expanding the auxiliary constants turns the translation into the interpretation.** -/
theorem Expanding.close (h : Expanding B aux k r ε) (wf : WellFormed K B r)
    (numbered : Numbered β r) {t : Tm}
    (uses : t.Uses (Known B r) fun _ => True) :
    (t.close (dagger aux k β r)).close ε = t.close (uniform k r) := by
  rw [Tm.close_close]
  refine Tm.close_congr uses (fun g known => ?_) fun i _ => ?_
  · simp only [Closing.after, dagger, Vector.dagger]
    split
    · rename_i some'
      rw [uniform_name wf numbered some']
      exact h.constant g (k (β g)) some'
    · rename_i no
      have none : opaques r g = none := by simpa using no
      rw [show (uniform k r).name g = .const g from unrolling_total none]
      exact h.other g known none
  · rw [show (uniform k r).fact i = reflTrue from unrolling_fact _ _ _]
    rfl

/-- **the expansion of an auxiliary body is the unrolling**, and the expansion of its type is the
translated type. -/
theorem Expanding.entry (h : Expanding B aux k r ε) (wf : WellFormed K B r) (numbered : Numbered β r) (p j : Nat)
    {d : Partial} (found : opaques r p = some d) :
    (auxEntry aux k β r p j).1.close ε = d.type.close (uniform k r) ∧
      (auxEntry aux k β r p j).2.close ε = unrollAt k r p j := by
  induction wf with
  | base => cases found
  | total wf fresh check ok ih => exact ih (h.tail (.total wf fresh check ok)) (numbered.tail (.total wf fresh check ok)) found
  | block wf here check ih => exact ih (h.tail (.block wf here check)) (numbered.tail (.block wf here check)) found
  | fact wf typed cb ok success ih => exact ih (h.tail (.fact wf typed cb ok success)) (numbered.tail (.fact wf typed cb ok success)) found
  | @partials r M wf nodup fresh check bodies ok ih =>
    have whole := WellFormed.partials wf nodup fresh check bodies ok
    have prev := h.tail whole
    have numbers := numbered.tail whole
    simp only [auxEntry, Vector.auxEntry, unrollAt]
    simp only [opaques, Option.or_eq_some_iff] at found
    have agree : ∀ {t : Tm}, t.Uses (Known B r) (fun _ => True) →
        t.close (uniform k (.partials M :: r)) = t.close (uniform k r) :=
      fun uses => extend_agrees fresh _ uses
    rcases found with here | ⟨none, old⟩
    · obtain ⟨mem, name⟩ := member_mem here
      have type := (check d mem).1.choose_spec.uses.mono (N' := Known B r) (K' := fun _ => True)
        (fun _ h => h) fun _ _ => trivial
      simp only [here, Option.isSome_some, ite_true]
      refine ⟨(prev.close wf numbers type).trans (agree type).symm, ?_⟩
      cases j with
      | zero =>
        simp only [Vector.layerBody, unroll, here, Option.map_some, Option.getD_some]
        exact prev.close wf numbers ((check d mem).2.uses.mono (fun _ h => h) fun _ _ => trivial)
      | succ j =>
        simp only [Vector.layerBody, unroll, here, Option.map_some, Option.getD_some]
        rw [Tm.close_close]
        refine Tm.close_congr ((bodies d mem).uses) (fun g known => ?_) fun i _ => ?_
        · simp only [Closing.after, Vector.step, Closing.extend]
          split
          · rename_i some'
            have out := h.constant g j (by simp [opaques, Option.isSome_or, some'])
            simp only [unrollAt, some', ite_true] at out
            exact out
          · rename_i no
            have none : member M g = none := by simpa using no
            have known' : Known B r g := known.imp id fun k => by simpa [opaques, none] using k
            have single := prev.close wf numbers (t := .const g) known'
            simpa only [Tm.close] using single
        · show reflTrue.close ε = (uniform k r).fact i
          rw [show (uniform k r).fact i = reflTrue from unrolling_fact _ _ _]
          rfl
    · simp only [none, Option.isSome_none, Bool.false_eq_true, ite_false]
      obtain ⟨a, b⟩ := ih prev numbers old
      exact ⟨a.trans (agree (wf.closed.partials old)).symm, b⟩

/-- every unrolling of a declared constant is closed. -/
theorem unrollAt_scoped (h : WellFormed K B r) (p j : Nat) : (unrollAt k r p j).Scoped 0 := by
  induction h with
  | base => trivial
  | total _ _ _ _ ih | block _ _ _ ih | fact _ _ _ _ _ ih => exact ih
  | @partials r M wf _ _ check bodies _ ih =>
    simp only [unrollAt]
    split
    · exact unroll_scoped (wf.unrolling_closed _) (fun d m => (check d m).2.scoped)
        (fun d m => (bodies d m).scoped) _ _
    · exact ih

/-- **every unrolling of a declared constant has the translated type** in the target. -/
theorem unrollAt_typed (wf : WellFormed (stratified run) B r)
    (just : Justified B (fun n => k (n + 1)) r) (p j : Nat) {d : Partial} (found : opaques r p = some d) :
    Judg (uniformTarget B k r).sig [] (.typed (unrollAt k r p j) (d.type.close (uniform k r))) := by
  induction wf with
  | base => cases found
  | total wf fresh check ok ih =>
    exact (ih (fun f => just (.there f)) found).extend
      ((wf.unrolled fun f => just (.there f)).grows (.total wf fresh check ok))
  | block wf here check ih =>
    exact (ih (fun f => just (.there f)) found).extend
      ((wf.unrolled fun f => just (.there f)).grows (.block wf here check))
  | fact wf typed cb ok success ih => exact ih (fun f => just (.there f)) found
  | @partials r M wf nodup fresh check bodies ok ih =>
    have agree : ∀ {t : Tm}, t.Uses (Known B r) (fun _ => True) →
        t.close (uniform k (.partials M :: r)) = t.close (uniform k r) :=
      fun uses => extend_agrees fresh _ uses
    simp only [opaques, Option.or_eq_some_iff] at found
    simp only [unrollAt]
    rcases found with here | ⟨none, old⟩
    · simp only [here, Option.isSome_some, ite_true]
      rw [agree ((check d (member_mem here).1).1.choose_spec.uses.mono (fun _ h => h)
        fun _ _ => trivial)]
      have u := wf.unrolled (depth := fun n => k (n + 1)) fun f => just (.there f)
      exact unroll_typed u.translates wf.formed wf.closed (wf.keeps _)
        (fun g h => .inl (wf.base_known h).1) u.defines.extends fresh check bodies j here
    · simp only [none, Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [agree (wf.closed.partials old)]
      exact ih (fun f => just (.there f)) old

open Classical in
/-- the closing which expands every auxiliary constant of a signature. -/
noncomputable def expand (aux : Nat → Nat → Nat) (k : Nat → Nat) (r : Stages) : Closing :=
  ⟨fun g => if h : ∃ p j, (opaques r p).isSome ∧ g = aux p j then
    unrollAt k r h.choose h.choose_spec.choose else .const g, fun _ => reflTrue⟩

/-- it expands the auxiliary constants and keeps the other names. -/
theorem expand_expanding (names : Auxiliary B r aux) : Expanding B aux k r (expand aux k r) := by
  refine ⟨fun g known _ => ?_, fun p j known => ?_, fun _ => rfl⟩
  · simp only [expand]
    split
    · rename_i h
      obtain ⟨p, j, _, rfl⟩ := h
      exact (names.unused p j known).elim
    · rfl
  · simp only [expand]
    split
    · rename_i h
      obtain ⟨a, b⟩ := names.injective h.choose_spec.choose_spec.2
      exact congr (congrArg (unrollAt k r) a.symm) b.symm
    · rename_i h
      exact (h ⟨p, j, known, rfl⟩).elim

/-- **the expansion is a translation of the presentation into the target** of the interpretation. -/
theorem Presented.expands (h : Presented run B aux k β r) (names : Auxiliary B r aux)
    (wf : WellFormed (stratified run) B r) (numbered : Numbered β r) (u : Unrolled run B (fun n => k (n + 1)) r)
    (just : Justified B (fun n => k (n + 1)) r) :
    Expands (present B aux k β r).sig (uniformTarget B k r).sig (expand aux k r) := by
  have ex := expand_expanding (B := B) (k := k) names
  have keep : (expand aux k r).Keeps B.program.sig := fun g found =>
    ex.other g (.inl (wf.base_known found).1) (wf.base_known found).2
  obtain ⟨fam, prims⟩ := wf.formed.fixed (r := []) keep u.defines.extends
  refine ⟨⟨fun g => ?_, fun _ => by simp [expand, Tm.Scoped]⟩, fun {f F} found => fam ?_,
    fun {o p} found => prims ?_, fun {g ks} found => ?_, fun {g A t} found => ?_,
    fun found => (by cases found), fun scope => scope.elim⟩
  · simp only [expand]
    split
    · exact unrollAt_scoped wf _ _
    · trivial
  · have : (present B aux k β r).sig.families f = some F := found
    rwa [h.defines.tables.1] at this
  · have : (present B aux k β r).sig.primitives o = some p := found
    rwa [h.defines.tables.2] at this
  · have old : B.program.sig.operations g = some ks := h.defines.operations ▸ found
    exact ⟨u.defines.extends.operations old, keep g (wf.formed.pure.ordered.called old)⟩
  · rcases h.definitions found with ⟨A', t', look, e⟩ | ⟨p, j, _, known, rfl, e⟩
    · cases e
      obtain ⟨ua, ut⟩ := wf.closed.definitions look
      have some' : ((load B r).sig.definitions g).isSome := by rw [look]; rfl
      have none := wf.disjoint some'
      rw [ex.close wf numbered ua, ex.close wf numbered ut, ex.other g (.inl some') none,
        ← show (uniform k r).name g = .const g from unrolling_total none]
      exact u.translates.total look
    · obtain ⟨d, some'⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨a, b⟩ := ex.entry wf numbered p j some'
      have e₁ : A = (auxEntry aux k β r p j).1 := congrArg Prod.fst e
      have e₂ : t = (auxEntry aux k β r p j).2 := congrArg Prod.snd e
      rw [e₁, e₂, a, b, ex.constant p j known]
      have typed := unrollAt_typed wf just p j some'
      exact ⟨typed, .reflexive typed⟩

/-- **a run fact settled in the presentation is justified in the interpretation.** -/
theorem WellFormed.justified (wf : WellFormed (stratified run) B r) (names : Auxiliary B r aux)
    (numbered : Numbered β r) (settled : Settled B aux k β r) : Justified B (fun n => k (n + 1)) r := by
  induction wf with
  | base => intro _ _ _ _ no; cases no
  | total wf fresh check ok ih =>
    intro _ _ _ _ f
    cases f with
    | there f => exact ih (names.tail (.total wf fresh check ok)) (numbered.tail (.total wf fresh check ok)) (fun f => settled (.there f)) f
  | block wf here check ih =>
    intro _ _ _ _ f
    cases f with
    | there f => exact ih (names.tail (.block wf here check)) (numbered.tail (.block wf here check)) (fun f => settled (.there f)) f
  | partials wf nodup fresh check bodies ok ih =>
    intro _ _ _ _ f
    cases f with
    | there f =>
      exact ih (names.tail (.partials wf nodup fresh check bodies ok))
        (numbered.tail (.partials wf nodup fresh check bodies ok)) (fun f => settled (.there f)) f
  | @fact r b budget steps unfoldings wf typed cb ok success ih =>
    have names' := names.tail (.fact wf typed cb ok success)
    have numbers := numbered.tail (.fact wf typed cb ok success)
    have just : Justified B (fun n => k (n + 1)) r := ih names' numbers fun f => settled (.there f)
    intro _ _ _ _ f
    cases f with
    | there f => exact just f
    | here =>
      have pre := Vector.WellFormed.presented wf names' numbers fun f => settled (.there f)
      have out := (pre.expands names' wf numbers (wf.unrolled just) just).pure (settled .here)
      simp only [Form.close] at out
      rw [(expand_expanding names').close wf numbers (typed.uses.mono (fun _ h => h) fun _ _ => trivial)]
        at out
      exact out



end Vector

/-- the interpretation with one depth for every block. -/
abbrev uniform (k : Nat) : Stages → Closing := Vector.uniform (fun _ => k)

/-- the target of the interpretation with one depth for every block. -/
abbrev uniformTarget (B : Base) (k : Nat) : Stages → Program := Vector.uniformTarget B (fun _ => k)

/-- the unrolling of a constant at a depth over the interpretation of its prefix. -/
abbrev unrollAt (k : Nat) : Stages → Nat → Nat → Tm := Vector.unrollAt (fun _ => k)

/-- the interpretation of a partial constant is its unrolling at the chosen depth. -/
theorem uniform_name {g : Nat} (known : (opaques r g).isSome) :
    (uniform k r).name g = unrollAt k r g k := by
  induction r with
  | nil => cases known
  | cons st r ih =>
    cases st with
    | partials M =>
      simp only [uniform, Vector.uniform, unrolling, Closing.extend, unrollAt, Vector.unrollAt]
      split
      · rfl
      · rename_i none
        refine ih ?_
        simpa [opaques, Option.isSome_or, none] using known
    | _ => exact ih known

/-- the scalar expansion is the vector expansion at a constant level. -/
abbrev Expanding (B : Base) (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) (ε : Closing) : Prop :=
  Vector.Expanding B aux (fun _ => k) r ε

/-- an expansion of a signature is an expansion of its prefix. -/
theorem Expanding.tail {st : Stage} (h : Expanding B aux k (st :: r) ε)
    (wf : WellFormed K B (st :: r)) : Expanding B aux k r ε := Vector.Expanding.tail h wf


/-- **expanding the auxiliary constants turns the translation into the interpretation.** -/
theorem Expanding.close (h : Expanding B aux k r ε) {t : Tm}
    (uses : t.Uses (Known B r) fun _ => True) :
    (t.close (dagger aux k r)).close ε = t.close (uniform k r) := by
  rw [Tm.close_close]
  refine Tm.close_congr uses (fun g known => ?_) fun i _ => ?_
  · simp only [Closing.after, dagger, Vector.dagger]
    split
    · rename_i some'
      rw [uniform_name some']
      exact h.constant g k some'
    · rename_i no
      have none : opaques r g = none := by simpa using no
      rw [show (uniform k r).name g = .const g from unrolling_total none]
      exact h.other g known none
  · rw [show (uniform k r).fact i = reflTrue from unrolling_fact _ _ _]
    rfl

/-- **the expansion of an auxiliary body is the unrolling**, and the expansion of its type is the
translated type. -/
theorem Expanding.entry (h : Expanding B aux k r ε) (wf : WellFormed K B r) (p j : Nat)
    {d : Partial} (found : opaques r p = some d) :
    (auxEntry aux k r p j).1.close ε = d.type.close (uniform k r) ∧
      (auxEntry aux k r p j).2.close ε = unrollAt k r p j := Vector.Expanding.entry (β := blockOf r) h wf (fun _ _ => rfl) p j found


/-- every unrolling of a declared constant is closed. -/
theorem unrollAt_scoped (h : WellFormed K B r) (p j : Nat) : (unrollAt k r p j).Scoped 0 := Vector.unrollAt_scoped h p j


/-- **every unrolling of a declared constant has the translated type** in the target. -/
theorem unrollAt_typed (wf : WellFormed (stratified run) B r)
    (just : Justified B (fun _ => k) r) (p j : Nat) {d : Partial} (found : opaques r p = some d) :
    Judg (uniformTarget B k r).sig [] (.typed (unrollAt k r p j) (d.type.close (uniform k r))) := Vector.unrollAt_typed wf just p j found


/-- the closing which expands every auxiliary constant of a signature. -/
noncomputable abbrev expand (aux : Nat → Nat → Nat) (k : Nat) (r : Stages) : Closing :=
  Vector.expand aux (fun _ => k) r

/-- it expands the auxiliary constants and keeps the other names. -/
theorem expand_expanding (names : Auxiliary B r aux) : Expanding B aux k r (expand aux k r) := Vector.expand_expanding names


/-- **the expansion is a translation of the presentation into the target** of the interpretation. -/
theorem Presented.expands (h : Presented run B aux k r) (names : Auxiliary B r aux)
    (wf : WellFormed (stratified run) B r) (u : Unrolled run B (fun _ => k) r)
    (just : Justified B (fun _ => k) r) :
    Expands (present B aux k r).sig (uniformTarget B k r).sig (expand aux k r) := Vector.Presented.expands h names wf (fun _ _ => rfl) u just


/-- **a run fact settled in the presentation is justified in the interpretation.** -/
theorem WellFormed.justified (wf : WellFormed (stratified run) B r) (names : Auxiliary B r aux)
    (settled : Settled B aux k r) : Justified B (fun _ => k) r := by
  have facts : Vector.Settled B aux (fun _ => k) (blockOf r) r := by
    intro i earlier b budget fact
    have result := settled fact
    unfold present at result
    rw [Vector.present_constant B aux k (blockOf earlier) (blockOf r) earlier] at result
    exact result
  intro i earlier b budget fact
  exact Vector.WellFormed.justified wf names (fun _ _ => rfl) facts fact


end LambdaP.Full.Stages