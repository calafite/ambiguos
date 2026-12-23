/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RuntimeCalls

/-!
# entering the branch at a constructor
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {env v w : Val} {e head : Expr}
  {ws vs : List Val} {i f j c n : Nat}

/-- inversion of successful method translation and execution. -/
theorem RealFields.methods {Γ t es b σ ρ} (h : RealFields U S R Γ t es b)
    (sub : SubTyped S σ Γ []) (supply : Supplies S R Γ σ ρ env)
    (er : eraseWith U totalName ρ (.methods head) t = some e) (run : Invoke R env e vs v) :
    ∃ xs, Values S R es (fun j => (b j).subst σ) (t.subst σ) (pack xs) ∧
      xs.length = es.length ∧ Invoke R env head (xs ++ vs) v := by
  induction h generalizing head vs with
  | nil => cases er; exact ⟨[], .nil, rfl, run⟩
  | cons ty h _ ih =>
    rw [eraseWith] at er
    obtain ⟨a, ea, tail⟩ := bindCode er
    obtain ⟨xs, vals, len, call⟩ := ih tail run
    obtain ⟨x, ev, prev⟩ := call.app
    have tx := ty.subst sub
    have rx := ev.real (h sub supply ea)
    simp only [Form.subst, Tm.subst_subst] at tx rx
    rw [base_subst] at vals
    exact ⟨x :: xs, .cons tx rx vals, congrArg Nat.succ len, prev⟩

/-- a successful variable evaluation gives a lookup. -/
theorem RunsTo.var (h : RunsTo R env (.var i) v) : env.look i = some v := by
  obtain ⟨_, _, run⟩ := h
  cases run with | var found => exact found

/-- the fixed arguments of a call are recovered from their binder slots. -/
theorem Invoke.vars (h : Invoke R env (applyVars e n ws.length) vs v)
    (bound : ∀ i w, ws[i]? = some w → env.look (n + (ws.length - 1 - i)) = some w) :
    Invoke R env e (ws ++ vs) v := by
  induction ws generalizing e with
  | nil => exact h
  | cons x xs ih =>
    have call := ih (e := .app e (.var (n + xs.length))) h (by
      intro i w get
      have prev := bound (i+1) w get
      rw [List.length_cons, show xs.length + 1 - 1 - (i+1) = xs.length - 1 - i by omega] at prev
      exact prev)
    obtain ⟨y, ev, out⟩ := call.app
    have same := bound 0 x rfl
    have eq : x = y := Option.some.inj (same.symm.trans ev.var)
    subst y
    exact out

/-- the generated table selects precisely the branch at the constructor index. -/
theorem select_table {bs : List Expr} (get : bs[c]? = some e) :
    (caseTable f j bs).select (tag f j c) = some e := by
  suffices ∀ d, ((bs.zipIdx d).foldr (fun (b, k) rest =>
      Expr.alt (tag f j k) b rest) .noalt).select (tag f j (d + c)) = some e by
    simpa [caseTable] using this 0
  induction bs generalizing c with
  | nil => cases get
  | cons b bs ih =>
    intro d
    simp only [List.zipIdx_cons, List.foldr_cons, Expr.select]
    cases c with
    | zero => cases get; simp
    | succ c =>
      rw [ite_eq_right (fun eq => by have := (tag_inj eq).2.2; omega),
        show d + (c + 1) = d + 1 + c by omega]
      exact ih get (d+1)

/-- the branch sees all fields, the major premise and the fixed arguments. -/
def branchEnv (fixed : List Val) (label : Nat) (fields : Val) :=
  fields.extend (.pair (.con label fields) (pushAll .nil fixed))

/-- execution of a generated body at a node reaches the corresponding branch. -/
theorem Invoke.branch {bs : List Expr} {fields}
    (h : Invoke R .nil (abstractions (ws.length + 1) (.case (.var 0) (caseTable f j bs)))
      (ws ++ [.con (tag f j c) fields]) v) (get : bs[c]? = some e) :
    RunsTo R (branchEnv ws (tag f j c) fields) e v := by
  obtain ⟨_, _, run⟩ := h.binders (by simp)
  simp only [pushAll, List.foldl_append, List.foldl_cons, List.foldl_nil] at run
  cases run with
  | caseCon scr sel ev =>
    cases scr with
    | var found =>
      cases found
      rw [select_table get] at sel
      cases sel
      exact ⟨_, _, ev⟩
  | caseLit scr => cases scr with | var found => cases found

/-- the fields extend the outer environment by the size of the tuple. -/
theorem pack_extra (env : Val) (xs : List Val) :
    Extra env xs.length ((pack xs).extend env) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons x ih

/-- a lookup in the field portion of the branch environment. -/
theorem pack_field (env : Val) (get : ws[i]? = some v) :
    ((pack ws).extend env).look i = some v := by
  induction ws generalizing i with
  | nil => cases get
  | cons x xs ih =>
    cases i with
    | zero => cases get; rfl
    | succ i => exact ih get

/-- a lookup in the fixed portion of the branch environment. -/
theorem branch_fixed (xs : List Val) (label : Nat) (get : ws[i]? = some v) :
    (branchEnv ws label (pack xs)).look (xs.length + 1 + (ws.length - 1 - i)) = some v := by
  unfold branchEnv
  rw [show xs.length + 1 + (ws.length - 1 - i) = (ws.length - 1 - i + 1) + xs.length by omega,
    (pack_extra _ _).look]
  exact pushAll_look get _

/-- a direct recursive call finds the same fixed arguments and the child
under any number of later bindings. -/
theorem RunsTo.child {names : Nat → Name} {xs : List Val} {label}
    (ext : Extra (branchEnv ws label (pack xs)) n env) (get : xs[i]? = some w)
    (run : RunsTo R env (childCall names ws.length xs.length i j 0 n) v) :
    Invoke R env (.glob (names j)) (ws ++ [w]) v := by
  have app : Invoke R env (.app (applyVars (.glob (names j)) (n + xs.length + 1) ws.length)
      (.var (i + n))) [] v := .done run
  obtain ⟨y, ev, call⟩ := app.app
  have eq := ev.var
  rw [ext.look, show (branchEnv ws label (pack xs)).look i = some w from pack_field _ get] at eq
  cases eq
  apply call.vars
  intro k z g
  rw [show n + xs.length + 1 + (ws.length - 1 - k) =
    xs.length + 1 + (ws.length - 1 - k) + n by omega, ext.look]
  exact branch_fixed xs label g

end LambdaP.Full
