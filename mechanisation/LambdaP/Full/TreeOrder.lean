/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TreePaths
import LambdaP.Full.Shapes

/-!
# the two inductions for reading a tree
-/

namespace LambdaP.Full

/-- the index conversion needed at the declaring prefix. both index tuples
and the parameters are already typed there. -/
def ReflectsIndices (U S : Signature) : Prop :=
  ∀ {f F} {j : Nat} {M : Member} {p ix iy}, U.families f = some F → F.members[j]? = some M →
    Judg U [] (.fields p (bound F.params) blank) →
    Judg U [] (.fields ix (bound M.indices) (p.spineSub blank)) →
    Judg U [] (.fields iy (bound M.indices) (p.spineSub blank)) →
    Judg S [] (.fieldsEqual ix iy (bound M.indices) (p.spineSub blank)) →
    Judg U [] (.fieldsEqual ix iy (bound M.indices) (p.spineSub blank))

/-- it suffices to reflect comparisons which carry witnesses in the ambient model. -/
def IndexAgreement (U S : Signature) (R : Runtime) : Prop :=
  ∀ {f F} {j : Nat} {M : Member} {p ix iy}, U.families f = some F → F.members[j]? = some M →
    Judg U [] (.fields p (bound F.params) blank) →
    Judg U [] (.fields ix (bound M.indices) (p.spineSub blank)) →
    Judg U [] (.fields iy (bound M.indices) (p.spineSub blank)) →
    SpineAt S R (bound M.indices) (p.spineSub blank) ix ix iy →
    Judg U [] (.fieldsEqual ix iy (bound M.indices) (p.spineSub blank))

/-- syntactic reflection applies to every witnessed comparison. -/
theorem ReflectsIndices.agreement {U S} (h : ReflectsIndices U S) (R : Runtime) :
    IndexAgreement U S R :=
  fun f m p l r w => h f m p l r w.second

/-- a prefix interpreted in the ambient model, with reflection on indices. -/
structure TreeWorld (U S : Signature) (R : Runtime) : Prop where
  prev : Ordered U
  ambient : Ordered S
  ext : Extends U S
  model : Interprets U S R
  indices : IndexAgreement U S R

/-- the reading of two related elements. spellings can differ, but both
deep reductions produce the same tree and a prefix representative exists. -/
def Reading (U S : Signature) (R : Runtime) (A x y : Tm) : Prop :=
  ∃ t u v w, Canonical U false t w ∧ Typed U t A ∧ Related S R A x t ∧
    Red S .deep x u ∧ Red S .deep y v ∧ Canonical S false u w ∧ Canonical S false v w ∧
    ∀ z, Canonical S false z w → Related S R A z z → Related S R A x z

/-- a visit to a field may use any prefix spelling at this nesting. -/
def Visit (U S : Signature) (R : Runtime) (n : Nest) (x : Tm) : Prop :=
  ∀ {A y}, Focus U A → Related S R A x y → (meaningOf S R A).nest = n → Reading U S R A x y

/-- the induction hypotheses at the strictly smaller ordinary fields. -/
def Below (U S : Signature) (R : Runtime) : Nest → Prop
  | .leaf => True
  | .node children => ∀ Δ t a x, Visit U S R (children Δ t a) x

/-- the direct recursive fields of a constructor already support the visit. -/
def Direct (P : Tm → Prop) : List Arg → Tm → Prop
  | .ordinary _ _ :: rest, .cons _ a => Direct P rest a
  | .recursive _ [] _ _ :: rest, .cons x a => P x ∧ Direct P rest a
  | .recursive _ (_ :: _) _ _ :: rest, .cons _ a => Direct P rest a
  | _, _ => True

variable {U S : Signature} {R : Runtime} {f j : Nat} {F : Family}
  {p ix x y A B : Tm} {n : Nest}

/-- the induction on direct recursive fields only needs head evaluation.
the relation at a different parameter spelling can be inverted again. -/
theorem DataRel.direct {P : Tm → Prop} {Φ}
    (rel : DataRel S Φ f F p (.value j ix x y))
    (node : ∀ {j m c C s q a}, F.members[j]? = some m → m.ctors[c]? = some C →
      Steps S s (.con f j c q a) → Direct P C.args a → P s) : P x := by
  let goal : DataMode → Prop
    | .value _ _ a _ => P a
    | .fields args _ _ a _ => Direct P args a
  suffices ∀ {mode}, DataRel S Φ f F p mode → goal mode from this rel
  intro mode h
  induction h with
  | value mem ctor _ _ red _ _ _ _ ih => exact node mem ctor red.1 ih
  | done => trivial
  | ordinary _ _ ih => exact ih
  | @recursive _ tele _ _ _ _ _ _ _ _ _ _ _ _ child tail =>
    cases tele with
    | nil => exact ⟨child _ _ _ _ .nil, tail⟩
    | cons => exact tail

/-- semantic typing of a closed tuple from the prefix. -/
theorem TreeWorld.fields {es b} (world : TreeWorld U S R) (ty : Judg U [] (.fields x es b)) :
    SpineAt S R es b x x x := by
  have h : LinkedFields S R [] es b x x := world.model ty
  have out := h (ρ := Tm.var) (σ := Tm.var) (τ := Tm.var) .nil .nil
  simpa only [Tm.subst_var] using out

/-- a closed prefix equality is interpreted by the ambient model. -/
theorem TreeWorld.equal {T} (world : TreeWorld U S R) (d : Equal U A B T) :
    Related S R T A B :=
  Linked.closed (world.model d)

/-- the interpretation of a type has unchanged nesting after conversion. -/
theorem Related.nest {i} (h : Related S R (.sort i) A B) :
    (meaningOf S R A).nest = (meaningOf S R B).nest := by
  rw [h.meanings.2.chosen]

/-- transport a reading back through a prefix conversion. -/
theorem Reading.back {i} (h : Reading U S R B x y) (world : TreeWorld U S R)
    (eq : Equal U A B (.sort i)) : Reading U S R A x y := by
  obtain ⟨t, u, v, w, ct, dt, link, dx, dy, cu, cv, compare⟩ := h
  have sem := world.equal eq
  exact ⟨t, u, v, w, ct, .conv dt (.symm eq), link.convert sem.symm, dx, dy, cu, cv,
    fun z c r => (compare z c (r.convert sem)).convert sem.symm⟩

/-- reading the literal case. -/
theorem Reading.literal (h : Related S R .litTy x y) : Reading U S R .litTy x y := by
  obtain ⟨k, link, l, r⟩ := h.literal
  refine ⟨_, _, _, _, .lit, .lit, link, l.deep .deepLit, r.deep .deepLit, .lit, .lit, ?_⟩
  intro z c _
  cases c
  exact link

/-- a product cannot be reached as a closed first order instance. -/
theorem Focus.no_product {k} (h : Focus U (.pi k A B)) (world : TreeWorld U S R) : False := by
  rcases h.head world.prev with e | ⟨_, _, _, _, _, _, _, _, e, _⟩
  · exact (world.equal e).pi_not_lit
  · exact (world.equal e).pi_not_data

/-- an ordinary field at any witnessed local tuple is a child of the
nesting of the family, including when the family has parameters. -/
theorem Below.field {Δ t a} (h : Below U S R n) (eq : familyNest S (meaningOf S R) F p = n)
    (decl : Declared F Δ t) (args : Spines S (meaningOf S R) Δ (p.spineSub blank) a a)
    (x : Tm) : Visit U S R (meaningOf S R (t.subst (a.spineSub (p.spineSub blank)))).nest x := by
  subst n
  unfold familyNest at h
  have recurs := @h Δ t a x
  simp only [decl, args, and_self, ↓reduceIte] at recurs
  intro A y; exact @recurs A y

end LambdaP.Full
