/-
author: Walter Linhares
created: 2026-12-24
modified: 2026-12-24
-/

import LambdaP.Full.RuntimeCalls

/-!
# running a higher-order primitive

a call of a higher-order primitive evaluates its retained arguments and runs the fixed body with one
variable for each. the application of the definition evaluates the same arguments, reads the global
and enters one closure for each. so a run of the call gives a run of the application with the same
value, at another cost. the application is typed by the premise of the rule, and its realiser is
the realiser of the call.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {P : Program} {Γ : Ctx} {ρ : Layout} {env v w : Val}
  {A a t T : Tm} {ks : List Bool} {e f c : Expr} {es : List Expr} {ws rest : List Val} {g : Nat}

/-- the code of an argument tuple, from the code of its members. -/
def tupleCode (es : List Expr) : Expr := es.foldr Expr.pair .nil

/-- binding the members of a tuple is entering one closure for each. -/
theorem pack_bindAll (ws : List Val) (env : Val) : (pack ws).bindAll env = pushAll env ws := by
  induction ws generalizing env with
  | nil => rfl
  | cons w ws ih => exact ih (.pair w env)

/-- a run of the code of a tuple runs its members in order. -/
theorem Many.ofTuple {n i : Nat} (run : Eval R env (tupleCode es) n i v) :
    ∃ ws, v = pack ws ∧ Many R env es ws := by
  induction es generalizing n i v with
  | nil => cases run; exact ⟨[], rfl, .nil⟩
  | cons e es ih =>
    cases run with
    | pair head tail =>
      obtain ⟨ws, rfl, many⟩ := ih tail
      exact ⟨_ :: ws, rfl, .cons ⟨_, _, head⟩ many⟩

/-- applying a function to an expression, before the remaining values. -/
theorem Invoke.apply {x : Expr} (arg : RunsTo R env x w) (h : Invoke R env f (w :: rest) v) :
    Invoke R env (.app f x) rest v := by
  obtain ⟨_, _, da⟩ := arg
  cases h with
  | more fn tail =>
    obtain ⟨_, _, df⟩ := fn
    cases tail with
    | done body => obtain ⟨_, _, db⟩ := body; exact .done ⟨_, _, .app df da db⟩
    | more next more => obtain ⟨_, _, db⟩ := next; exact .more ⟨_, _, .app df da db⟩ more

/-- applying a function to a list of expressions, before the remaining values. -/
theorem Invoke.applyAll (args : Many R env es ws) :
    ∀ {f rest}, Invoke R env f (ws ++ rest) v → Invoke R env (es.foldl Expr.app f) rest v := by
  induction args with
  | nil => exact fun h => h
  | cons one _ ih => exact fun h => ih (.apply one h)

/-- the code of a full tuple is the tuple of the codes of its retained members, and the code of the
application applies the function to the same codes. -/
theorem erase_apps {names : Nat → Name} (fits : a.Fits ks)
    (er : eraseWith U names ρ (.fields ks) a = some c) :
    ∃ es, c = tupleCode es ∧ es.length = ks.count true ∧
      ∀ {t f}, eraseWith U names ρ .term t = some f →
        eraseWith U names ρ .term (apps t ks a) = some (es.foldl Expr.app f) := by
  induction ks generalizing a c with
  | nil =>
    cases a <;> first | exact fits.elim | skip
    cases er
    exact ⟨[], rfl, rfl, fun h => h⟩
  | cons k ks ih =>
    cases a <;> first | exact fits.elim | skip
    case cons x s =>
      cases k with
      | true =>
        rw [eraseWith] at er
        obtain ⟨one, more, head, tail, rfl⟩ := binaryCode er
        obtain ⟨es, rfl, size, code⟩ := ih fits tail
        refine ⟨one :: es, rfl, by simp [size], fun {t f} h => ?_⟩
        exact code (t := .app true t x) (by rw [eraseWith, h, head]; rfl)
      | false =>
        rw [eraseWith] at er
        obtain ⟨es, rfl, size, code⟩ := ih fits er
        refine ⟨es, rfl, by simp [size], fun {t f} h => ?_⟩
        exact code (t := .app false t x) (by rwa [eraseWith])

/-- the code of a term with a binder for each mark abstracts the retained ones. -/
theorem erase_binders {names : Nat → Name} (binders : (methodBody ks t).isSome = true)
    (er : eraseWith U names ρ .term t = some e) : ∃ b, e = abstractions (ks.count true) b := by
  induction ks generalizing t ρ e with
  | nil => exact ⟨e, rfl⟩
  | cons k ks ih =>
    obtain ⟨_, body⟩ := Option.isSome_iff_exists.1 binders
    obtain ⟨D, b, rfl, next⟩ := methodBody_step body
    have left : (methodBody ks b).isSome = true := by rw [next]; rfl
    cases k with
    | true =>
      have own : Expr.lam <$> eraseWith U names (ρ.push true) .term b = some e := by
        simpa only [eraseWith] using er
      obtain ⟨c, code, rfl⟩ := unaryCode own
      obtain ⟨d, rfl⟩ := ih left code
      exact ⟨d, by simp [abstractions]⟩
    | false =>
      obtain ⟨d, rfl⟩ := ih left (by simpa only [eraseWith] using er)
      exact ⟨d, by simp⟩

/-- **a call of a higher-order primitive realises its type.** a run of the call is a run of the
application, whose realiser is given. -/
theorem RealTerm.call (model : Interprets S S R) (runs : P.Runs R) (calls : P.Callable)
    (op : P.sig.operations g = some ks) (fits : a.Fits ks)
    (same : Judg S Γ (.equal (.call g ks a) (apps (.const g) ks a) T))
    (app : RealTerm U S R Γ (apps (.const g) ks a) T) : RealTerm U S R Γ (.call g ks a) T := by
  intro σ ρ env e sub supply er _ _ v run
  rw [eraseWith] at er
  obtain ⟨_, args, rfl⟩ := unaryCode er
  obtain ⟨es, rfl, size, code⟩ := erase_apps fits args
  obtain ⟨body, bodies⟩ := calls g ks op
  cases run with
  | hprim input result =>
    obtain ⟨ws, rfl, many⟩ := Many.ofTuple input
    rw [runs.higher g ks body op bodies, pack_bindAll] at result
    have start : Invoke R .nil (abstractions (ks.count true) body) ws v := by
      rw [← size, ← many.length]
      exact RunsTo.binders ⟨_, _, result⟩
    have whole : Invoke R env (es.foldl Expr.app (.glob (totalName g))) [] v :=
      .applyAll many (.name (by rwa [List.append_nil]) ((runs.definitions g).trans bodies))
    have ev : RunsTo R env (es.foldl Expr.app (.glob (totalName g))) v := by
      cases whole with | done ev => exact ev
    exact (ev.real (app sub supply (code rfl))).equal model (.symm (same.subst sub))

end LambdaP.Full
