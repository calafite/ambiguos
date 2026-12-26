/-
author: Walter Linhares
created: 2026-12-24
modified: 2026-12-24
-/

import LambdaP.Full.LamsBeta
import LambdaP.Full.Realisation

/-!
# higher-order primitives as the paper states them

a higher-order primitive has a telescope of arguments, a result type and a fixed term over earlier
pure declarations. it is declared as the definition which abstracts the term over the arguments,
and as an operation. this file proves the rules of the paper from the three rules of the calculus:
a call on arguments along the telescope has the result type at the arguments, equal arguments give
equal calls, and a call is equal to the term at the arguments. the runtime body is the erasure of
the term, and evaluation has the rule of the paper with its cost.
-/

set_option autoImplicit false

namespace LambdaP.Full

/-- a higher-order primitive: its marked arguments, its result type and the term it abbreviates. -/
structure Abbreviation where
  arguments : List (Bool × Tm)
  result : Tm
  term : Tm

/-- the marks of the arguments. -/
abbrev Abbreviation.marks (q : Abbreviation) : List Bool := q.arguments.map Prod.fst

/-- the types of the arguments, each over the earlier ones. -/
abbrev Abbreviation.types (q : Abbreviation) : List Tm := q.arguments.map Prod.snd

/-- the type of the definition: the product over the arguments. -/
abbrev Abbreviation.type (q : Abbreviation) : Tm := pis q.arguments q.result

/-- the kernel term of the definition: the abstraction over the arguments. -/
abbrev Abbreviation.whole (q : Abbreviation) : Tm := lams q.arguments q.term

/-- the checks of the paper: the arguments form a telescope, and the term has the result type over
the arguments. -/
structure Abbreviation.Checked (S : Signature) (q : Abbreviation) : Prop where
  arguments : Valid S [] (bound q.types)
  result : IsType S (bindCtx q.arguments []) q.result
  term : Judg S (bindCtx q.arguments []) (.typed q.term q.result)

/-- declares a higher-order primitive. -/
def Signature.abbreviate (S : Signature) (g : Nat) (q : Abbreviation) : Signature :=
  (S.define g q.type q.whole).callable g q.marks

/-- a signature which has a higher-order primitive, with its checks. -/
structure Signature.Offers (S : Signature) (g : Nat) (q : Abbreviation) : Prop where
  definition : S.definitions g = some (q.type, q.whole)
  operation : S.operations g = some q.marks
  checked : q.Checked S

variable {S T : Signature} {P : Program} {R : Runtime} {q : Abbreviation} {g : Nat} {Γ : Ctx}
  {a a' : Tm} {σ : Sub} {ds : List (Bool × Tm)}

/-! ## declaration -/

/-- a valid telescope stays valid in a larger signature. -/
theorem Valid.extend {Δ : Ctx} {es : List Entry} (h : Valid S Δ es) (ext : Extends S T) :
    Valid T Δ es := by
  induction h with
  | nil => exact .nil
  | cons ty _ ih => exact .cons ⟨_, ty.choose_spec.extend ext⟩ ih

/-- the checks hold in a larger signature. -/
theorem Abbreviation.Checked.extend (h : q.Checked S) (ext : Extends S T) : q.Checked T :=
  ⟨h.arguments.extend ext, ⟨_, h.result.choose_spec.extend ext⟩, h.term.extend ext⟩

/-- the definition of a checked primitive is a checked definition. -/
theorem Abbreviation.Checked.definition (h : q.Checked S) :
    DefinitionChecked S q.type q.whole := by
  obtain ⟨i, type⟩ := h.arguments.pis_type h.result
  have typed := Judg.lams h.arguments h.result h.term
  exact ⟨type.scoped, typed.scoped, ⟨i, type⟩, typed⟩

/-- the binders of an abstraction over a telescope are those of the telescope. -/
theorem methodBody_lams (ds : List (Bool × Tm)) (t : Tm) :
    methodBody (ds.map Prod.fst) (lams ds t) = some t := by
  induction ds with
  | nil => rfl
  | cons d ds ih => obtain ⟨k, A⟩ := d; simpa [lams, methodBody] using ih

/-- a new definition with a free name is not an operation. -/
theorem Ordered.notCalled (sig : Ordered S) (fresh : S.definitions g = none) :
    S.operations g = none := by
  cases found : S.operations g with
  | none => rfl
  | some ks =>
    have known := sig.called found
    rw [fresh] at known
    cases known

/-- **a checked higher-order primitive can be declared.** -/
theorem Abbreviation.Checked.ordered (h : q.Checked S) (sig : Ordered S)
    (fresh : S.definitions g = none) : Ordered (S.abbreviate g q) :=
  .higher (A := q.type) (body := q.whole) (.define sig fresh h.definition) (sig.notCalled fresh)
    (by simp [Signature.define, insertAt]) (by rw [methodBody_lams]; rfl)

/-- declaring a higher-order primitive extends the signature. -/
theorem Extends.abbreviate (sig : Ordered S) (q : Abbreviation)
    (fresh : S.definitions g = none) : Extends S (S.abbreviate g q) :=
  (Extends.define q.type q.whole fresh).trans
    (.higher (S := S.define g q.type q.whole) q.marks (sig.notCalled fresh))

/-- the declaration offers the primitive. -/
theorem Abbreviation.Checked.offers (h : q.Checked S) (sig : Ordered S)
    (fresh : S.definitions g = none) : (S.abbreviate g q).Offers g q where
  definition := by simp [Signature.abbreviate, Signature.callable, Signature.define, insertAt]
  operation := by simp [Signature.abbreviate, Signature.callable, insertAt]
  checked := h.extend (.abbreviate sig q fresh)

/-- a larger signature offers the same primitive. -/
theorem Signature.Offers.extend (h : S.Offers g q) (ext : Extends S T) : T.Offers g q :=
  ⟨ext.definitions h.definition, ext.operations h.operation, h.checked.extend ext⟩

/-! ## the rules of the paper -/

/-- a tuple along the telescope is a full tuple. -/
theorem Judg.full (d : Judg S Γ (.fields a (bound (ds.map Prod.snd)) σ)) :
    a.Fits (ds.map Prod.fst) := by
  induction ds generalizing a σ with
  | nil => cases d; trivial
  | cons _ ds ih => cases d with | cons _ rest => exact ih rest

/-- both tuples of an equality along the telescope are full. -/
theorem Judg.fullBoth (d : Judg S Γ (.fieldsEqual a a' (bound (ds.map Prod.snd)) σ)) :
    a.Fits (ds.map Prod.fst) ∧ a'.Fits (ds.map Prod.fst) := by
  induction ds generalizing a a' σ with
  | nil => cases d; exact ⟨trivial, trivial⟩
  | cons _ ds ih => cases d with | consEq _ rest => exact ih rest

/-- the defined name has the product type, read at the substitution of the empty telescope. -/
theorem Signature.Offers.name (h : S.Offers g q) :
    Judg S Γ (.typed (.const g) (q.type.subst blank)) ∧
      Judg S Γ (.equal (.const g) (q.whole.subst blank) (q.type.subst blank)) := by
  obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := h.checked.definition
  rw [closed_subst ca, closed_subst cb]
  exact ⟨.const h.definition ca cb dA dt, .unfold h.definition ca cb dA dt⟩

/-- **a call has the result type at its arguments.** -/
theorem Signature.Offers.typed (h : S.Offers g q)
    (args : Judg S Γ (.fields a (bound q.types) blank)) :
    Judg S Γ (.typed (.call g q.marks a) (q.result.instSpine a)) :=
  .call h.operation args.full (.apps_type h.name.1 args)

/-- **equal arguments give equal calls.** -/
theorem Signature.Offers.equal (h : S.Offers g q)
    (args : Judg S Γ (.fieldsEqual a a' (bound q.types) blank)) :
    Judg S Γ (.equal (.call g q.marks a) (.call g q.marks a') (q.result.instSpine a)) :=
  .callCong h.operation args.fullBoth.1 args.fullBoth.2
    (.apps_equal (.reflexive h.name.1) args)

/-- **a call is equal to the term at the arguments.** -/
theorem Signature.Offers.unfolds (h : S.Offers g q)
    (args : Judg S Γ (.fields a (bound q.types) blank)) :
    Judg S Γ (.equal (.call g q.marks a) (q.term.instSpine a) (q.result.instSpine a)) :=
  .trans (.callApps h.operation args.full (.apps_type h.name.1 args))
    (.trans (.apps_equal h.name.2 args.fields_refl)
      (.lams_apps_equal h.checked.arguments h.checked.result h.checked.term .empty args))

/-! ## the runtime body and the cost -/

/-- the variables of the arguments: a retained one is a variable, an omitted one has no code. -/
def argumentLayout (ρ : Layout) (ks : List Bool) : Layout := ks.foldl Layout.push ρ

/-- the code of an abstraction over a telescope abstracts the retained arguments over the code of
the term. -/
theorem erase_lams (names : Nat → Name) (ds : List (Bool × Tm)) (t : Tm) : ∀ (ρ : Layout),
    eraseWith S names ρ .term (lams ds t) =
      (eraseWith S names (argumentLayout ρ (ds.map Prod.fst)) .term t).map
        (abstractions ((ds.map Prod.fst).count true)) := by
  induction ds with
  | nil => intro ρ; exact Option.map_id'.symm
  | cons d ds ih =>
    obtain ⟨k, A⟩ := d
    intro ρ
    cases k with
    | true =>
      simp only [lams, eraseWith, ih, argumentLayout, List.map_cons, List.foldl_cons,
        List.count_cons_self]
      cases eraseWith S names _ .term t <;> rfl
    | false =>
      simp only [lams, eraseWith, ih, argumentLayout, List.map_cons, List.foldl_cons]
      rw [List.count_cons_of_ne (by decide)]

/-- **a checked higher-order primitive can be declared in a pure program**, when its term has code.
the declaration keeps the code of the abstraction for the use of the primitive as a function. -/
theorem Abbreviation.Checked.pure {e : Expr} (h : q.Checked P.sig) (pure : Pure P)
    (fresh : P.sig.definitions g = none) (ok : Erasable P.sig q.whole)
    (code : eraseWith P.sig totalName (argumentLayout .openVars q.marks) .term q.term = some e) :
    Pure ⟨P.sig.abbreviate g q,
      insertAt P.bodies g (abstractions (q.marks.count true) e)⟩ := by
  have whole : erase P.sig q.whole = some (abstractions (q.marks.count true) e) := by
    unfold erase
    rw [erase_lams, code]
    rfl
  have kept : erase (P.sig.define g q.type q.whole) q.whole = erase P.sig q.whole :=
    eraseWith_families (S := P.sig) (T := P.sig.define g q.type q.whole) rfl _ _ _
  exact .higher (A := q.type) (body := q.whole) (.define pure fresh h.definition ok whole)
    (pure.ordered.notCalled fresh) (by simp [Signature.define, insertAt])
    (by rw [methodBody_lams]; rfl) (by simp [insertAt]) (kept.trans whole)

/-- **the runtime body of the primitive is the erasure of its term.** -/
theorem Program.entry_abbreviate (P : Program) (q : Abbreviation) (g : Nat) (e : Expr) :
    (Program.mk (P.sig.abbreviate g q)
      (insertAt P.bodies g (abstractions (q.marks.count true) e))).entry g = e := by
  simp [Program.entry, Signature.abbreviate, Signature.callable, insertAt, underLams_abstractions]

/-- evaluation of the arguments from left to right, with the total steps and unfoldings. -/
inductive Together (R : Runtime) (env : Val) : List Expr → Nat → Nat → List Val → Prop where
  | nil : Together R env [] 0 0 []
  | cons {e es s u s' u' w ws} : Eval R env e s u w → Together R env es s' u' ws →
      Together R env (e :: es) (s + s') (u + u') (w :: ws)

/-- the code of a tuple evaluates its members in order, at no other cost. -/
theorem tupleCode_eval {env v : Val} {es : List Expr} {s u : Nat} :
    Eval R env (tupleCode es) s u v ↔ ∃ ws, v = pack ws ∧ Together R env es s u ws := by
  induction es generalizing s u v with
  | nil =>
    constructor
    · intro d; cases d; exact ⟨[], rfl, .nil⟩
    · rintro ⟨ws, rfl, d⟩; cases d; exact .nil
  | cons e es ih =>
    constructor
    · intro d
      cases d with
      | pair one more =>
        obtain ⟨ws, rfl, rest⟩ := ih.1 more
        exact ⟨_ :: ws, rfl, .cons one rest⟩
    · rintro ⟨ws, rfl, d⟩
      cases d with
      | cons one rest => exact .pair one (ih.2 ⟨_, rfl, rest⟩)

/-- **the rule of the paper for a higher-order primitive, with its cost**: the arguments are
evaluated from left to right, the body runs with one variable for each value and nothing else, and
the call adds one step, whatever the number of arguments. -/
theorem higher_eval {env v : Val} {es : List Expr} {s u : Nat} :
    Eval R env (.hprim g (tupleCode es)) s u v ↔
      ∃ ws s₁ u₁ s₂ u₂, Together R env es s₁ u₁ ws ∧
        Eval R (pushAll .nil ws) (R.higher g) s₂ u₂ v ∧ s = 1 + s₂ + s₁ ∧ u = u₁ + u₂ := by
  constructor
  · intro d
    cases d with
    | hprim input body =>
      obtain ⟨ws, rfl, all⟩ := tupleCode_eval.1 input
      rw [pack_bindAll] at body
      exact ⟨ws, _, _, _, _, all, body, by omega, rfl⟩
  · rintro ⟨ws, s₁, u₁, s₂, u₂, all, body, rfl, rfl⟩
    rw [← pack_bindAll] at body
    rw [show 1 + s₂ + s₁ = s₁ + s₂ + 1 by omega]
    exact .hprim (tupleCode_eval.2 ⟨ws, rfl, all⟩) body

end LambdaP.Full
