/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealPrimitive

/-!
# realisation of canonical trees of direct families and of tables on literals

a canonical tree of any family with no parameters, closed field types and all fields retained is
realised by its runtime tree. tables whose arguments are literals are read without any decoding of
data, so the arguments are literal tuples and only the result is a canonical tree.
-/

namespace LambdaP.Full

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {A t : Tm} {v : Val}

/-- the realisation property of canonical syntax at a closed judgement. -/
def RealTree (S : Signature) (R : Runtime) : Form → Prop
  | .typed t A => ∀ v, Canonical S false t v → Real S R A t v
  | .fields a es b => ∀ v, Canonical S true a v → Values S R es b a v
  | _ => True

/-- canonical syntax of a direct signature is realised by its runtime tree. the conversion case
transports the realiser to the stated type. -/
theorem Judg.realTree {J} (d : Judg S Γ J) (world : DirectWorld S R) :
    Γ = [] → RealTree S R J := by
  induction d <;> intro ctx <;> subst_vars <;> simp only [RealTree] <;> try trivial
  case nil => intro v h; cases h; exact .nil
  case cons ty _ head tail =>
    intro v tree
    cases tree with
    | cons a b => exact .cons ty (head rfl _ a) (tail rfl _ b)
  case lit =>
    intro v h
    cases h
    unfold Real
    rw [(lit_meaning S R).chosen]
    exact ⟨_, .refl .lit, rfl⟩
  case con f F j M c C p a found mem ctor params _ _ _ fields _ =>
    intro v h
    cases h with
    | con found' mem' ctor' kept _ _ tree =>
      rw [found] at found'
      cases found'
      rw [mem] at mem'
      cases mem'
      rw [ctor] at ctor'
      cases ctor'
      obtain ⟨none, members⟩ := world.direct f F found
      rw [none] at params
      have ps := params.fields_nil
      subst p
      have args := fields rfl _ tree
      have res := ((members M (List.mem_of_getElem? mem)).2 C (List.mem_of_getElem? ctor)).1
      rw [resultIndices, res, Tm.subst]
      exact world.node found mem ctor (args.fielded (entries_all_kept kept))
  case conv _ eq head _ =>
    intro v tree
    exact (head rfl v tree).convert world.model eq
  all_goals intro _ tree; cases tree

/-- literal tuples: the numbers of a spine of literals. -/
def litsTm : List Nat → Tm
  | [] => .nil
  | n :: ns => .cons (.lit n) (litsTm ns)

/-- the runtime tuple of the numbers of literals. -/
def litsVal : List Nat → Val
  | [] => .nil
  | n :: ns => .pair (.lit n) (litsVal ns)

/-- a canonical tuple with a literal runtime tuple is the tuple of the literals. -/
theorem Canonical.lits {ns : List Nat} {a : Tm} (h : Canonical S true a (litsVal ns)) :
    a = litsTm ns := by
  induction ns generalizing a with
  | nil => cases h; rfl
  | cons n ns ih =>
    cases h with
    | cons head tail =>
      cases head
      rw [litsTm, ih tail]

/-- realised arguments at literal types are literals, up to typed conversion. -/
theorem Values.lits {ts : List Tm} {σ : Sub} {a : Tm} (h : Values S R (bound ts) σ a v)
    (all : ∀ A ∈ ts, A = .litTy) :
    ∃ ns, v = litsVal ns ∧ Judg S [] (.fieldsEqual a (litsTm ns) (bound ts) σ) := by
  induction ts generalizing σ a v with
  | nil => cases h; exact ⟨[], rfl, .nilEq⟩
  | cons A ts ih =>
    cases h with
    | cons ty real rest =>
      have lit : A = .litTy := all A (List.mem_cons_self ..)
      subst lit
      obtain ⟨n, rfl, red⟩ := Real.literal real
      obtain ⟨ns, rfl, eqs⟩ := ih rest (fun B m => all B (List.mem_cons_of_mem _ m))
      exact ⟨n :: ns, rfl, .consEq red.2.2 eqs⟩

variable {P : Program} {o : Nat} {p : Primitive}

/-- **tables on literals are read.** the arguments are literal tuples with one canonical
spelling, and the answer is a canonical tree of a direct family or a literal. -/
theorem Literal.reads (sig : Ordered P.sig) (world : DirectWorld P.sig R)
    (lit : ∀ {o p}, P.sig.primitives o = some p → ∀ A ∈ p.args, A = .litTy)
    (runs : P.Runs R) : PrimitiveReads P R := by
  intro o p a v w found args entry
  obtain ⟨U, prev, ext, check⟩ := sig.primitivePrefix found
  obtain ⟨raw, out, key, lookup, tree⟩ := runs.primitives o p found v w entry
  obtain ⟨z, _, rep, fields, ty, _⟩ := check.representative key lookup
  obtain ⟨ns, rfl, eqs⟩ := args.lits (lit found)
  have rawEq := Canonical.lits key
  have repEq := Canonical.lits (rep.extend ext)
  have typed := fields.extend ext
  obtain ⟨_, result⟩ := check.result.1
  have res := result.extend ext
  have conv := res.functional args.typed.arguments (repEq ▸ eqs).argumentsEq
  have table := (key.lookup (rep.extend ext) p).symm.trans lookup
  have eq := Judg.primCompute found table rep.closed.1 tree.closed.1 typed.isSpine typed res
    (ty.extend ext)
  have real := (Judg.realTree (ty.extend ext) world rfl) _ tree
  exact (real.convert world.model (.symm conv)).equal world.model
    (.symm (.trans (.primCong found (repEq ▸ eqs) res) (.convEq eq (.symm conv))))

end LambdaP.Full
