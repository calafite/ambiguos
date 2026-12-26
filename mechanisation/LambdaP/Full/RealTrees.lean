/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealNodes
import LambdaP.Full.Quote

/-!
# realisation of canonical primitive answers and readback of the arguments
-/

namespace LambdaP.Full

/-- a typed canonical term and its tuple version in a plain signature. -/
def TreeTest (S : Signature) (R : Runtime) : Form → Prop
  | .typed t A => ∀ v, Canonical S false t v → quoteVal false v = t ∧ Real S R A t v
  | .fields a es b => ∀ v, Canonical S true a v → quoteVal true v = a ∧ Values S R es b a v
  | _ => True

variable {S U : Signature} {R : Runtime} {Γ : Ctx} {σ : Sub} {A t : Tm} {v : Val}

/-- canonical syntax at a closed judgement supplies exactly its recorded tree.
the conversion case transports the realiser to the stated type. -/
theorem Judg.treeTest {J} (d : Judg S Γ J) (world : PlainWorld S R) :
    Γ = [] → TreeTest S R J := by
  induction d <;> intro ctx <;> subst_vars <;> simp only [TreeTest] <;> try trivial
  case nil => intro v h; cases h; exact ⟨rfl, .nil⟩
  case cons ty _ head tail =>
    intro v tree
    cases tree with
    | cons a b =>
      obtain ⟨e, r⟩ := head rfl _ a
      obtain ⟨f, s⟩ := tail rfl _ b
      exact ⟨by rw [quoteVal, e, f], .cons ty r s⟩
  case lit =>
    intro v h
    cases h
    refine ⟨rfl, ?_⟩
    unfold Real
    rw [(lit_meaning S R).chosen]
    exact ⟨_, .refl .lit, rfl⟩
  case con f F j M c C p a found mem ctor params _ _ _ fields _ =>
    intro v h
    cases h with
    | con _ _ _ _ _ _ tree =>
      obtain ⟨none, members⟩ := world.plain f F found
      rw [none] at params
      have ps := params.fields_nil
      subst p
      obtain ⟨e, args⟩ := fields rfl _ tree
      have res := ((members M (List.mem_of_getElem? mem)).2 C (List.mem_of_getElem? ctor)).1
      have all := ((members M (List.mem_of_getElem? mem)).2 C (List.mem_of_getElem? ctor)).2
      have node := world.toModelWorld.node found mem ctor (by rw [none]; exact .nil)
        (args.fielded (entries_all_kept (fun a h => (all a h).kept)))
      have idx : resultIndices f F C Tm.nil a = .nil := by rw [resultIndices, res]; rfl
      rw [idx] at node
      rw [resultIndices, res, Tm.subst, quoteVal, untag_tag, e]
      exact ⟨rfl, node⟩
  case conv _ eq head _ =>
    intro v tree
    obtain ⟨e, h⟩ := head rfl v tree
    exact ⟨e, h.convert world.model eq⟩
  all_goals intro _ tree; cases tree

/-- read back a realiser at any plain argument type. -/
theorem PlainWorld.read (world : PlainWorld S R) (ext : Extends U S)
    (sub : SubTyped S σ Γ [])
    (shape : Judg U Γ (.equal A .litTy (.sort 0)) ∨
      ∃ f F j, U.families f = some F ∧ F.Plain ∧ (∃ M, F.members[j]? = some M) ∧
        Judg U Γ (.equal A (.data f j .nil .nil) (.sort F.level)))
    (ty : Typed S t (A.subst σ)) (real : Real S R (A.subst σ) t v) :
    Equal S t (quoteVal false v) (A.subst σ) := by
  rcases shape with eq | ⟨f, F, j, found, _, ⟨M, mem⟩, eq⟩
  · have e : Equal S (A.subst σ) .litTy (.sort 0) := (eq.extend ext).subst sub
    obtain ⟨n, rfl, r⟩ := (real.convert world.model e).literal
    exact .convEq r.2.2 (.symm e)
  · have e : Equal S (A.subst σ) (.data f j .nil .nil) (.sort F.level) := (eq.extend ext).subst sub
    obtain ⟨z, tree, dz, ez, value⟩ := world.sig.plainBack (.refl S) world.model world.plain
      f F j M (ext.families found) mem t v (.conv ty e) (real.convert world.model e)
    have back := CtorTree.quote world.plain tree ⟨_, dz⟩ v value
    rw [back]
    exact .convEq ez (.symm e)

/-- the runtime tuple determines a convertible spine even for dependent calls. -/
theorem Values.read {ts} (h : Values S R (bound ts) σ t v) (world : PlainWorld S R)
    (ext : Extends U S) (types : PlainArgs U Γ ts) (sub : SubTyped S σ Γ []) :
    Judg S [] (.fieldsEqual t (quoteVal true v) (bound ts) σ) := by
  induction ts generalizing Γ σ t v with
  | nil => cases h; exact .nilEq
  | cons A ts ih =>
    cases h with
    | cons ty real rest =>
      have next : PlainArgs U (A :: Γ) ts := by
        intro before B after e
        have out := types (A :: before) B after (by rw [e]; rfl)
        rw [List.reverse_cons, List.append_assoc] at out
        exact out
      exact .consEq (world.read ext sub (types [] A ts rfl) ty real)
        (ih rest next (sub.cons ty))

end LambdaP.Full
