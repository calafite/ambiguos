/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.TelescopeModel

/-!
# atomic computation in a prefix

a tree is read in the ambient model. its prefix representative fixes the
result type and both evaluations use the same table entry.
-/

namespace LambdaP.Full

/-- read a typed prefix input, and compare the arguments with any prefix
representative of that tree. -/
def Primitive.Reads (U S : Signature) (R : Runtime) (p : Primitive) : Prop :=
  ∀ {a b c}, SpineAt S R (bound p.args) blank a b c →
    ∃ t u v w, Canonical U true t w ∧ Judg U [] (.fields t (bound p.args) blank) ∧
      Red S .deep b u ∧ Red S .deep c v ∧ Canonical S true u w ∧ Canonical S true v w ∧
      ∀ z, Canonical U true z w → Judg U [] (.fields z (bound p.args) blank) →
        SpineAt S R (bound p.args) blank a a z

variable {U S : Signature} {R : Runtime} {p : Primitive} {o : Nat}
  {a b c t out : Tm}

/-- deep evaluation may begin with any number of head steps. -/
theorem Steps.deep (h : Steps S a b) (d : Red S .deep b c) : Red S .deep a c := by
  induction h with
  | refl => exact d
  | step e _ ih => exact .deepStep e (ih d)

/-- the typed equation can be taken at a prefix spelling and then converted. -/
theorem Primitive.Checked.equation (h : p.Checked U) (ext : Extends U S)
    (found : S.primitives o = some p) (entry : p.lookup t = some out)
    (dt : Judg U [] (.fields t (bound p.args) blank)) (d : Typed U out (p.result.instSpine t))
    (ct : t.Scoped 0) (co : out.Scoped 0)
    (args : SpineAt S R (bound p.args) blank a b c)
    (rep : SpineAt S R (bound p.args) blank a a t) :
    Equal S (.prim o b) out (p.result.instSpine a) := by
  obtain ⟨_, ty⟩ := h.result.1
  have result := ty.extend ext
  have eq := Judg.primCompute found entry ct co dt.isSpine (dt.extend ext) result (d.extend ext)
  have change := result.functional rep.first.1.arguments rep.second.argumentsEq
  exact .trans (.symm (.primCong found args.first.2 result))
    (.trans (.primCong found rep.second result) (.convEq eq (.symm change)))

/-- related arguments yield related results by one kernel step on each side. -/
theorem Primitive.Checked.model (h : p.Checked U) (ext : Extends U S)
    (ih : Interprets U S R) (found : S.primitives o = some p) (read : p.Reads U S R) :
    p.Model S R o := by
  intro a b c args pair
  obtain ⟨t, u, v, w, tree, dt, left, right, hu, hv, compare⟩ := read args
  obtain ⟨out, entry⟩ := h.total _ _ tree dt
  obtain ⟨z, _, rep, dz, d, hw⟩ := h.representative tree entry
  have rel := compare z rep dz
  obtain ⟨_, types⟩ := h.results ext ih rel
  have output : Linked S R [] (p.result.instSpine z) out out := ih d
  have eq := h.equation ext found ((rep.lookup tree p).trans entry) dz d
    rep.closed.1 hw.closed.1 args rel
  exact (output.closed.convert types.symm).contracts pair eq
    (.step (.prim found left ((hu.lookup tree p).trans entry)) (.refl _))
    (.step (.prim found right ((hv.lookup tree p).trans entry)) (.refl _))

/-- every argument type converts to literals in its preceding context. -/
def LiteralArgs (U : Signature) (Γ : Ctx) (ts : List Tm) : Prop :=
  ∀ before A after, ts = before ++ A :: after →
    Judg U (before.reverse ++ Γ) (.equal A .litTy (.sort 0))

/-- literal tuples have one raw spelling even if other types have parameters. -/
theorem LiteralArgs.read {Γ ts σ τ} (h : LiteralArgs U Γ ts) (ih : Interprets U S R)
    (types : Telescope S R Γ ts) (base : Env S R Γ σ τ) (typed : SubTyped U τ Γ [])
    (args : SpineAt S R (bound ts) σ a b c) :
    ∃ t w, Canonical U true t w ∧ Canonical S true t w ∧
      Judg U [] (.fields t (bound ts) τ) ∧ Red S .deep b t ∧ Red S .deep c t ∧
      SpineAt S R (bound ts) σ a a t ∧ ∀ z, Canonical U true z w → z = t := by
  induction ts generalizing Γ σ τ a b c with
  | nil =>
    cases args
    exact ⟨_, _, .nil, .nil, .nil, .deepNil, .deepNil, .nil, fun _ e => by cases e; rfl⟩
  | cons A ts rest =>
    cases args with
    | @cons _ _ _ x y z _ _ _ l r tail =>
      have eq : Judg U Γ (.equal A .litTy (.sort 0)) := h [] _ _ rfl
      have m : Linked S R Γ (.sort 0) A .litTy := ih eq
      have ty := m base.left base
      have l' : Related S R .litTy x y := l.convert ty
      have r' : Related S R .litTy x z := r.convert ty
      obtain ⟨n, d, sy, sz⟩ := (l'.symm.trans r').literal
      have arg := (l'.trans d).convert ty.symm
      have lit : Typed U (.lit n) (A.subst τ) := .conv .lit (.symm (eq.subst typed))
      obtain ⟨i, form, sem⟩ := types.head
      have h' : LiteralArgs U (A :: Γ) ts := by
        intro before B after e
        have next := h (A :: before) B after (by rw [e]; rfl)
        rw [List.reverse_cons, List.append_assoc] at next
        exact next
      obtain ⟨t, w, cu, cs, dt, db, dc, rel, uniq⟩ :=
        rest h' types.tail (base.push ⟨i, form⟩ (sem base.left base) arg) (typed.cons lit) tail
      refine ⟨.cons (.lit n) t, _, .cons .lit cu, .cons .lit cs, .cons lit dt,
        .deepCons (sy.deep .deepLit) db, .deepCons (sz.deep .deepLit) dc,
        .cons arg.left arg rel, ?_⟩
      intro q e
      cases e with
      | cons head trail => cases head; rw [uniq _ trail]

/-- literal arguments meet the tree condition for an arbitrary dependent result. -/
theorem Primitive.Checked.readLiterals (h : p.Checked U) (ext : Extends U S)
    (ih : Interprets U S R) (lit : LiteralArgs U [] p.args) : p.Reads U S R := by
  intro a b c args
  obtain ⟨t, w, cu, cs, dt, l, r, rel, unique⟩ := lit.read ih (h.telescope ext ih)
    (.nil (τ := blank)) .empty args
  exact ⟨t, t, t, w, cu, dt, l, r, cs, cs, fun z e _ => (unique z e).symm ▸ rel⟩

end LambdaP.Full
