/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreeTables

/-!
# separating canonical trees in an extension
-/

namespace LambdaP.Full

/-- a canonical value cannot inhabit a product and every canonical term
related to it in the ambient signature has the same runtime tree. -/
def Separates (S : Signature) (R : Runtime) (A x : Tm) (v : Val) : Prop :=
  Related S R A x x ∧ (meaningOf S R A).shape ≠ .pi ∧
    ∀ {y w}, Canonical S false y w → Related S R A x y → v = w

/-- separation at each entry in a constructor telescope. -/
inductive Separated (S : Signature) (R : Runtime) : List Entry → Sub → Tm → Val → Prop where
  | nil {b} : Separated S R [] b .nil .nil
  | cons {a x v w b e es} : Separates S R (e.type.subst b) x w →
      Separated S R es (if e.binds then Sub.cons x b else b) a v →
      Separated S R (e :: es) b (.cons x a) (.pair w v)

/-- the two cases of the induction on prefix typing. -/
def Separation (U S : Signature) (R : Runtime) : Form → Prop
  | .typed x A => ∀ v, Canonical U false x v → Separates S R A x v
  | .fields a es b => ∀ v, Canonical U true a v → Separated S R es b a v
  | _ => True

variable {U S : Signature} {R : Runtime} {F : Family} {f : Nat} {M : Member} {C : Ctor}
  {p x y A : Tm} {v w : Val} {Γ : Ctx}

/-- use the fundamental lemma of a prefix on a closed judgement. -/
theorem Interprets.closedTerm (model : Interprets U S R) (d : Typed U x A) :
    Related S R A x x :=
  Linked.closed (model d)

/-- use the fundamental lemma of a prefix on a closed equality. -/
theorem Interprets.closedEqual (model : Interprets U S R) (d : Equal U x y A) :
    Related S R A x y :=
  Linked.closed (model d)

/-- use the fundamental lemma of a prefix on a closed telescope. -/
theorem Interprets.closedFields {es b} (model : Interprets U S R)
    (d : Judg U [] (.fields x es b)) : SpineAt S R es b x x x := by
  have h : LinkedFields S R [] es b x x := model d
  have out := h (ρ := Tm.var) (σ := Tm.var) (τ := Tm.var) .nil .nil
  simpa only [Tm.subst_var] using out

/-- read the two canonical spines at the parameters of the left constructor.
a functional child is impossible at a canonical field. -/
theorem Separated.agree {before rest : List Arg} {l r : Sub}
    (d : Presentation S R f F) (params : Parameters S R F p)
    (m : M ∈ F.members) (c : C ∈ M.ctors) (shape : C.args = before ++ rest)
    (loc : Locals S R F p p (before.filterMap Arg.ordinary?) l l)
    (left : Separated S R (entries f F.params.length (ordinals before) rest) l x v)
    (right : Canonical S true y w)
    (rel : DataRel S (meaningOf S R) f F p (.fields rest l r x y)) :
    v = w := by
  induction rest generalizing before l r x y v w with
  | nil => cases left; cases rel; cases right; rfl
  | cons arg rest ih =>
    have next : C.args = (before ++ [arg]) ++ rest := by simp [shape]
    cases left with
    | cons hd tl =>
      cases rel with
      | ordinary e tail =>
        cases right with
        | cons node more =>
          have ty := ((d.types _ _ (.ordinary m c shape)).2 loc.env loc.env).meanings.1
          have pair := CheckedPair.related ⟨e.1, e.2.1, e.2.2.1⟩ ty e.2.2.2
          rw [hd.2.2 node pair]
          refine congrArg (Val.pair _)
            (ih next (loc.extend d m c shape pair.left) ?_ more tail)
          rw [ordinals_snoc]; exact tl
      | @recursive k ds j ix _ _ _ _ _ _ _ child typed tail =>
        cases ds with
        | nil =>
          cases right with
          | cons node more =>
            have both := d.directField params m c shape loc (.recursive child typed tail)
            rw [hd.2.2 node both.1]
            refine congrArg (Val.pair _) (ih next loc.recursive ?_ more tail)
            rw [ordinals_snoc]; exact tl
        | cons domain ds =>
          obtain ⟨mark, D⟩ := domain
          have piShape {A B z} (h : Related S R (.pi mark A B) z z) :
              (meaningOf S R (.pi mark A B)).shape = .pi := by
            obtain ⟨_, _, meaning, _⟩ := h
            rw [meaning.chosen]; exact Meaning.pi_shape meaning
          exact (hd.2.1 (piShape (A := D.subst l) (B :=
            (pis ds (.data f j (varSpine F.params.length
              (ordinals before + (ds.length + 1))) ix)).subst l.up) hd.1)).elim

/-- canonical terms typed in the prefix separate trees in every ambient
interpretation of that prefix. -/
theorem Judg.separates {J} (d : Judg U Γ J) (sig : Ordered U) (ext : Extends U S)
    (model : Interprets U S R) : Γ = [] → Separation U S R J := by
  induction d <;> intro ctx <;> subst_vars <;> simp only [Separation] <;> try trivial
  case nil => intro v h; cases h; exact .nil
  case cons _ _ head tail =>
    intro v tree
    cases tree with
    | cons a b => exact .cons (head rfl _ a) (tail rfl _ b)
  case lit =>
    intro v h
    cases h
    refine ⟨Interprets.closedTerm model .lit, ?_, ?_⟩
    · rw [(lit_meaning S R).chosen]; intro eq; cases eq
    · intro y w tree pair
      obtain ⟨_, _, left, right⟩ := pair.literal
      cases left.of_value trivial
      cases tree <;> cases right.of_value trivial
      rfl
  case con f F j M c C p a found mem ctor params args form _ fields _ =>
    intro v h
    cases h with
    | con _ _ _ _ _ _ tree =>
      obtain ⟨d⟩ := (sig.checked.family found).presentation ext model (ext.families found)
      have ps := Interprets.closedFields model params
      have inds := Interprets.closedFields model
        ((sig.checked.family found).result_fields mem ctor params args)
      have meaning := d.meaning mem ps inds
      refine ⟨Interprets.closedTerm model (.con found mem ctor params args form), ?_, ?_⟩
      · rw [meaning.chosen]; intro eq; cases eq
      · intro y w canon pair
        have node : DataRel S (meaningOf S R) f F p
            (.value j (resultIndices f F C p a) (.con f j c p a) y) :=
          (pair.atMeaning meaning).2.2.2
        cases node with
        | value m ct _ _ first second rel _ _ =>
          cases first.fixed trivial
          rw [mem] at m
          cases m
          rw [ctor] at ct
          cases ct
          cases canon with
          | lit => cases second.fixed trivial
          | con _ _ _ _ _ _ tuple =>
            cases second.fixed trivial
            have same := Separated.agree d ps (List.mem_of_getElem? mem)
              (List.mem_of_getElem? ctor) (before := []) rfl (d.locals ps) (fields rfl _ tree) tuple rel
            rw [same]
  case conv _ eq head _ =>
    intro v tree
    obtain ⟨rel, shape, test⟩ := head rfl v tree
    have change := Interprets.closedEqual model eq
    refine ⟨rel.convert change, ?_, fun canon pair => test canon (pair.convert change.symm)⟩
    rw [change.meanings.2.chosen]
    exact shape
  all_goals intro _ tree; cases tree

end LambdaP.Full
