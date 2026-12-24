/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Translation

/-!
# elimination of definitions

the first assertion of the substitution lemma of the paper: the total definitions of a pure
signature can be replaced by their defining terms. the names are replaced in declaration order. so
a closed type of the smaller signature which has an inhabitant in the larger one has an inhabitant
in the smaller one.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S T : Signature} {κ : Closing}

/-- every definition of an ordered signature is checked in the signature. -/
theorem Ordered.definition (h : Ordered S) {g : Nat} {A t : Tm}
    (found : S.definitions g = some (A, t)) : DefinitionChecked S A t := by
  have extend : ∀ {U V : Signature} {A t : Tm}, Extends U V → DefinitionChecked U A t →
      DefinitionChecked V A t :=
    fun e d => ⟨d.1, d.2.1, ⟨_, d.2.2.1.choose_spec.extend e⟩, d.2.2.2.extend e⟩
  induction h with
  | empty => cases found
  | family _ fresh _ ih => exact extend (Extends.family _ fresh) (ih found)
  | operation _ fresh _ ih => exact extend (Extends.operation _ fresh) (ih found)
  | higher _ fresh _ _ ih => exact extend (Extends.higher _ fresh) (ih found)
  | define _ fresh check ih =>
    refine extend (Extends.define _ _ fresh) ?_
    simp only [Signature.define, insertAt] at found
    split at found
    · cases found; exact check
    · exact ih found

/-- the checks of a primitive which are used after its declaration. -/
structure Primitive.Typed (S : Signature) (p : Primitive) : Prop where
  args : ∀ before t after, p.args = before ++ t :: after → IsType S before.reverse t
  result : IsType S p.args.reverse p.result
  table : ∀ key out, p.table key = some out → ∃ A, Judg S [] (.typed out A)

/-- every primitive of an ordered signature is typed in the signature. -/
theorem Ordered.primitive (h : Ordered S) {o : Nat} {p : Primitive}
    (found : S.primitives o = some p) : p.Typed S := by
  have extend : ∀ {U V : Signature} {p : Primitive}, Extends U V → p.Typed U → p.Typed V :=
    fun e d => ⟨fun a b c eq => ⟨_, (d.args a b c eq).choose_spec.extend e⟩,
      ⟨_, d.result.choose_spec.extend e⟩,
      fun k out eq => ⟨_, (d.table k out eq).choose_spec.extend e⟩⟩
  induction h with
  | empty => cases found
  | family _ fresh _ ih => exact extend (Extends.family _ fresh) (ih found)
  | define _ fresh _ ih => exact extend (Extends.define _ _ fresh) (ih found)
  | higher _ fresh _ _ ih => exact extend (Extends.higher _ fresh) (ih found)
  | operation _ fresh check ih =>
    refine extend (Extends.operation _ fresh) ?_
    simp only [Signature.operation, insertAt] at found
    split at found
    · cases found
      refine ⟨fun a b c e => (check.args a b c e).1, check.result.1, fun key out e => ?_⟩
      obtain ⟨a, v, w, _, _, _, typed, _⟩ := check.entries key out e
      exact ⟨_, typed⟩
    · exact ih found

/-- every higher-order primitive of an ordered signature is one of its definitions. -/
theorem Ordered.called (h : Ordered S) {g : Nat} {ks : List Bool}
    (found : S.operations g = some ks) : (S.definitions g).isSome = true := by
  induction h with
  | empty => cases found
  | family _ _ _ ih => exact ih found
  | operation _ _ _ ih => exact ih found
  | define _ _ _ ih =>
    have old := ih found
    simp only [Signature.define, insertAt]
    split
    · rfl
    · exact old
  | higher _ _ here _ ih =>
    simp only [Signature.callable, insertAt] at found
    split at found
    · subst g
      exact Option.isSome_iff_exists.2 ⟨_, here⟩
    · exact ih found

/-- a base with a given signature, used to read a pure judgement as a source judgement. -/
def bareBase (S : Signature) : Stages.Base := ⟨⟨S, fun _ => none⟩, fun _ _ => none⟩

/-- a calculus with no evaluator and no run facts. -/
def bareCalculus : Stages.Calculus := ⟨fun _ _ _ _ _ => False, fun _ _ _ _ _ => False⟩

/-- **a typed pure term mentions only defined names and no run fact.** -/
theorem Judg.uses {Γ : Ctx} {t A : Tm} (d : Judg S Γ (.typed t A)) :
    t.Uses (fun g => (S.definitions g).isSome) (fun _ => False) := by
  refine (d.source (K := bareCalculus) (B := bareBase S) (r := []) rfl).uses.mono ?_ ?_
  · intro g h
    rcases h with h | h
    · exact h
    · cases h
  · rintro i ⟨_, _, _, h⟩
    exact h

/-- a typed argument list mentions only defined names and no run fact. -/
theorem Judg.fieldsUses {Γ : Ctx} {s : Tm} {es : List Entry} {b : Sub}
    (d : Judg S Γ (.fields s es b)) :
    s.Uses (fun g => (S.definitions g).isSome) (fun _ => False) := by
  refine (d.source (K := bareCalculus) (B := bareBase S) (r := []) rfl).named.2.mono ?_ ?_
  · intro g h
    rcases h with h | h
    · exact h
    · cases h
  · rintro i ⟨_, _, _, h⟩
    exact h

/-- a closing which leaves the definitions of a signature alone. -/
def Closing.Keeps (κ : Closing) (S : Signature) : Prop :=
  ∀ g, (S.definitions g).isSome → κ.name g = .const g

/-- a typed term over a signature is fixed by a closing which keeps its definitions. -/
theorem Judg.fixed {Γ : Ctx} {t A : Tm} (d : Judg S Γ (.typed t A)) (keep : κ.Keeps S) :
    Fixed κ t := d.uses.fixed keep

/-- a position of a list as a split. -/
theorem split_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ before after, xs = before ++ x :: after := List.append_of_mem h

/-- a checked family is fixed by a closing which keeps the definitions of its prefix. -/
theorem Family.Checked.fixed {F : Family} (h : F.Checked S) (keep : κ.Keeps S) : F.Fixed κ := by
  cases h with
  | intro targets params _ types uses =>
    refine ⟨fun t m => ?_, fun M hM => ⟨fun t m => ?_, fun C hC => ⟨fun a m => ?_, ?_⟩⟩⟩
    · obtain ⟨before, after, e⟩ := split_of_mem m
      exact (params before t after e).fixed keep
    · obtain ⟨before, after, e⟩ := split_of_mem m
      exact (types _ _ (.index hM e)).fixed keep
    · obtain ⟨before, after, e⟩ := split_of_mem m
      cases a with
      | ordinary k t => exact (types _ _ (.ordinary hM hC e)).fixed keep
      | recursive k tele j ix =>
        refine ⟨fun d hd => ?_, ?_⟩
        · obtain ⟨b, a, e'⟩ := split_of_mem hd
          exact (types _ _ (.domain hM hC e e')).fixed keep
        · have small := targets M hM C hC k tele j ix m
          exact (uses _ _ _ (.child hM hC e (List.getElem?_eq_getElem small))).fieldsUses.fixed keep
    · exact (uses _ _ _ (.result hM hC)).fieldsUses.fixed keep

/-- a typed primitive is fixed by a closing which keeps the definitions of its signature. -/
theorem Primitive.Typed.fixed {p : Primitive} (h : p.Typed S) (keep : κ.Keeps S) : p.Fixed κ := by
  refine ⟨fun t m => ?_, h.result.choose_spec.fixed keep, fun key out e =>
    (h.table key out e).choose_spec.fixed keep⟩
  obtain ⟨before, after, e⟩ := split_of_mem m
  exact (h.args before t after e).choose_spec.fixed keep

/-- a signature obtained from another by finitely many checked definitions. -/
inductive DefinesOver (S : Signature) : Signature → Prop
  | refl : DefinesOver S S
  | define {T g A t} : DefinesOver S T → T.definitions g = none → DefinitionChecked T A t →
      DefinesOver S (T.define g A t)

/-- definitions keep a signature ordered. -/
theorem DefinesOver.ordered (h : DefinesOver S T) (sig : Ordered S) : Ordered T := by
  induction h with
  | refl => exact sig
  | define _ fresh check ih => exact .define ih fresh check

/-- a signature obtained by definitions is an extension. -/
theorem DefinesOver.extends (h : DefinesOver S T) : Extends S T := by
  induction h with
  | refl => exact ⟨id, id, id, id⟩
  | define _ fresh _ ih => exact ih.trans (.define _ _ fresh)

/-- definitions add no family and no primitive. -/
theorem DefinesOver.tables (h : DefinesOver S T) :
    T.families = S.families ∧ T.primitives = S.primitives := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | define _ _ _ ih => exact ih

/-- definitions add no higher-order primitive. -/
theorem DefinesOver.operations (h : DefinesOver S T) : T.operations = S.operations := by
  induction h with
  | refl => rfl
  | define _ _ _ ih => exact ih

/-- definitional extensions compose. -/
theorem DefinesOver.trans {U : Signature} (h : DefinesOver S T) (k : DefinesOver T U) :
    DefinesOver S U := by
  induction k with
  | refl => exact h
  | define _ fresh check ih => exact .define ih fresh check

/-- the closing which replaces nothing. -/
def Closing.names : Closing := ⟨.const, fun _ => .void⟩

/-- a closing with one name replaced. -/
def Closing.set (κ : Closing) (g : Nat) (t : Tm) : Closing :=
  ⟨fun h => if h = g then t else κ.name h, κ.fact⟩

/-- the pure judgements as a translation: the condition on families, primitives and definitions. -/
abbrev Expands (T S : Signature) (κ : Closing) : Prop :=
  Stages.Translates bareCalculus (bareBase T) [] S κ

/-- a pure judgement is preserved by a translation of its signature. -/
theorem Stages.Translates.pure {Γ : Ctx} {J : Form} (h : Expands T S κ) (d : Judg T Γ J) :
    Judg S (closeCtx κ Γ) (J.close κ) :=
  h.judg (d.source (K := bareCalculus) (B := bareBase T) (r := []) rfl)

/-- a closing which replaces every definition by a term convertible to it, and which keeps the names
of the higher-order primitives. -/
structure Unfolds (T : Signature) (κ : Closing) : Prop where
  definitions : ∀ {g A t}, T.definitions g = some (A, t) →
    Judg T [] (.equal (.const g) (κ.name g) A)
  operations : ∀ {g ks}, T.operations g = some ks → κ.name g = .const g

/-- what unfolding means for each judgement: the subject is convertible to its translation. -/
def Unfolded (T : Signature) (κ : Closing) (Γ : Ctx) : Form → Prop
  | .typed t A => Judg T Γ (.equal t (t.close κ) A)
  | .fields s es b => Judg T Γ (.fieldsEqual s (s.close κ) es b)
  | _ => True

/-- **definitions are abbreviations**: a typed term is convertible to the term with its definitions
replaced. -/
theorem Unfolds.judg {Γ : Ctx} {J : Form} (h : Unfolds T κ) (d : Judg T Γ J) :
    Unfolded T κ Γ J := by
  induction d <;> simp only [Unfolded, Tm.close] at *
  case nil => exact .nilEq
  case cons a s => exact .consEq a s
  case var found => exact .reflexive (.var found)
  case sort => exact .reflexive .sort
  case pi a b => exact .piCong a b
  case lam _ dB _ a _ b => exact .lamCong a dB b
  case app f a => exact .appCong f a
  case letE a x b => exact .letCong a x b
  case void => exact .reflexive .void
  case abort a e => exact .abortCong a e
  case id a x y => exact .idCong a x y
  case refl a x => exact .reflCong a x
  case jElim a x y q p d => exact .jCong a x y q p d
  case litTy => exact .reflexive .litTy
  case lit => exact .reflexive .lit
  case prim found _ type a _ => exact .primCong found a type
  case const found _ _ _ _ _ _ => exact (h.definitions found).equalInContext
  case data found mem dp dix targets params small types uses p ix _ _ _ =>
    exact .dataCong found mem p ix (.data found mem dp dix targets params small types uses)
  case con found mem ctor _ _ type p a _ => exact .conCong found mem ctor p a type
  case elim found mem motive _ _ _ _ _ p ms hs ix s =>
    exact .elimCong found mem motive p ms hs ix s
  case split found mem motive _ _ _ _ _ p ms hs ix s =>
    exact .splitCong found mem motive p ms hs ix s
  case conv eq t _ => exact .convEq t eq
  case call found fits _ eq =>
    rw [apps_close _ fits.isSpine, Tm.close, h.operations found] at eq
    exact .callCong found fits (fits.close κ) eq
  case litCase branches _ _ _ _ p b d s =>
    refine .litCaseCong branches (branches.close κ) p (fun v => ?_) (fun v x x' f f' => ?_) d s
    · rw [find_close _ branches, Option.isSome_map]
    · rw [find_close _ branches, f] at f'
      cases f'
      exact b v x f

/-- **elimination of definitions.** the definitions of an extension are replaced by closed terms
of the smaller signature, and every judgement is preserved. the names of the smaller signature are
kept, and every definition is convertible to the term which replaces it. -/
theorem DefinesOver.eliminate (h : DefinesOver S T) (sig : Ordered S) :
    ∃ κ : Closing, κ.Keeps S ∧ Expands T S κ ∧ Unfolds T κ := by
  induction h with
  | refl =>
    have keep : Closing.names.Keeps S := fun _ _ => rfl
    refine ⟨Closing.names, keep, ⟨⟨fun _ => trivial, fun _ => trivial⟩, fun found => ⟨found, ?_⟩,
      fun found => ⟨found, (sig.primitive found).fixed keep⟩, fun found => ⟨found, rfl⟩,
      fun {g A t} found => ?_, fun found => (by cases found), fun scope => scope.elim⟩,
      fun {g A t} found => ?_, fun _ => rfl⟩
    · exact (sig.checked.family found).fixed keep
    · obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := sig.definition found
      rw [show A.close _ = A from dA.fixed keep, show t.close _ = t from dt.fixed keep]
      exact ⟨.const found ca cb dA dt, .unfold found ca cb dA dt⟩
    · obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := sig.definition found
      exact .reflexive (.const found ca cb dA dt)
  | @define T g A t prev fresh check ih =>
    obtain ⟨κ, keep, elim, unfolds⟩ := ih
    have sigT := prev.ordered sig
    have base : S.definitions g = none := by
      cases e : S.definitions g with
      | none => rfl
      | some d =>
        have := prev.extends.definitions e
        rw [fresh] at this
        cases this
    have keep' : (κ.set g (t.close κ)).Keeps S := by
      intro h' found
      have ne : h' ≠ g := by
        intro e
        subst e
        rw [base] at found
        cases found
      simp only [Closing.set, ite_eq_right ne]
      exact keep h' found
    have agree : ∀ {Γ u A}, Judg T Γ (.typed u A) → u.close (κ.set g (t.close κ)) = u.close κ := by
      intro Γ u A d
      refine Tm.close_congr d.uses (fun h' found => ?_) fun _ no => no.elim
      have ne : h' ≠ g := by
        intro e
        subst e
        rw [fresh] at found
        cases found
      simp only [Closing.set, ite_eq_right ne]
    have ext : Extends T (T.define g A t) := .define A t fresh
    have called : ∀ {h' ks}, (T.define g A t).operations h' = some ks →
        (κ.set g (t.close κ)).name h' = .const h' := fun found =>
      keep' _ (sig.called (prev.operations ▸ found))
    refine ⟨κ.set g (t.close κ), keep', ⟨⟨fun h' => ?_, elim.closed.fact⟩, fun {f F} found => ?_,
      fun {o p} found => ?_, fun found => ?_, fun {h' A' t'} found => ?_,
      fun found => (by cases found), fun scope => scope.elim⟩, fun {h' A' t'} found => ?_, called⟩
    · simp only [Closing.set]
      split
      · exact Tm.close_scoped elim.closed check.2.1
      · exact elim.closed.name h'
    · have found' : S.families f = some F := by
        have : T.families f = some F := found
        rwa [prev.tables.1] at this
      exact ⟨found', (sig.checked.family found').fixed keep'⟩
    · have found' : S.primitives o = some p := by
        have : T.primitives o = some p := found
        rwa [prev.tables.2] at this
      exact ⟨found', (sig.primitive found').fixed keep'⟩
    · exact ⟨prev.operations ▸ found, called found⟩
    · change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · rename_i e
        subst e
        cases found
        obtain ⟨_, _, ⟨i, dA⟩, dt⟩ := check
        rw [agree dA, agree dt]
        simp only [Closing.set, ite_true]
        exact ⟨elim.pure dt, .reflexive (elim.pure dt)⟩
      · rename_i ne
        obtain ⟨_, _, ⟨i, dA⟩, dt⟩ := sigT.definition found
        rw [agree dA, agree dt]
        simp only [Closing.set, ite_eq_right ne]
        exact elim.total found
    · have whole := found
      change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · rename_i e
        subst e
        cases found
        obtain ⟨ca, cb, ⟨i, dA⟩, dt⟩ := check
        simp only [Closing.set, ite_true]
        exact .trans (.unfold whole ca cb (dA.extend ext) (dt.extend ext))
          ((unfolds.judg dt : Judg T [] (.equal t (t.close κ) A)).extend ext)
      · rename_i ne
        simp only [Closing.set, ite_eq_right ne]
        exact (unfolds.definitions found).extend ext

/-- **a definitional extension is conservative**: a closed type of the smaller signature with an
inhabitant in the extension has one in the smaller signature. -/
theorem DefinesOver.conservative (h : DefinesOver S T) (sig : Ordered S) {A t : Tm}
    (type : IsType S [] A) (d : Judg T [] (.typed t A)) : ∃ u, Judg S [] (.typed u A) := by
  obtain ⟨κ, keep, elim, _⟩ := h.eliminate sig
  obtain ⟨i, dA⟩ := type
  have out := elim.pure d
  simp only [Form.close] at out
  rw [show A.close κ = A from dA.fixed keep] at out
  exact ⟨_, out⟩

end LambdaP.Full
