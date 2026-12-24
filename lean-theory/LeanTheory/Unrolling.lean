/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LeanTheory.Interpretation

/-!
# conservativity by unrolling

a signature is a sequence of mutual blocks of partial constants and of run facts. a partial constant
has a type, an inhabitant and a body, where the constants of its own block are variables. each
constant is interpreted by a finite iterate of its body, started at the inhabitants. a run fact is
interpreted by any proof of its translation. the evaluator is an abstract relation, and adequacy is
the hypothesis which supplies these proofs.
-/

set_option autoImplicit false

namespace LeanTheory

open Lean4Lean VEnv

/-! ## signatures with partial constants and run facts -/

/-- one partial constant of a block. in the body, the variable with number `i` is the member with
number `i` of the block. -/
structure Member where
  /-- the name of the opaque constant. -/
  name : Name
  /-- the declared type. -/
  type : VExpr
  /-- the inhabitant which was found for the type. -/
  witness : VExpr
  /-- the written body, over one variable for each member of the block. -/
  body : VExpr

/-- one step of a signature. the members of a block have the same universe parameters. -/
inductive Stage
  /-- a mutual block of partial constants. -/
  | block (uvars : Nat) (members : List Member)
  /-- an axiom which says that a boolean is true. -/
  | fact (name : Name) (uvars : Nat) (test : VExpr)

/-- the proposition that a boolean is equal to `true`. -/
def isTrue (b : VExpr) : VExpr :=
  .app (.app (.app (.const `Eq [.succ .zero]) (.const `Bool [])) b) (.const `Bool.true [])

/-- the opaque constant of a member. the logic has no equation for it. -/
def Member.declaration (uvars : Nat) (m : Member) : VConstVal :=
  { name := m.name, uvars := uvars, type := m.type }

/-- the inert declarations of one step. -/
def Stage.declarations : Stage → List VConstVal
  | .block n members => members.map (Member.declaration n)
  | .fact h n b => [{ name := h, uvars := n, type := isTrue b }]

/-- the inert declarations of a signature, the latest first. -/
def declarations (Δ : List Stage) : List VConstVal := Δ.flatMap Stage.declarations

/-- adds a list of constants, if all the names are fresh and distinct. -/
def declare (B : VEnv) : List VConstVal → Option VEnv
  | [] => some B
  | c :: cs => (declare B cs).bind fun B' => B'.addConst c.name c.toVConstant

/-- a well-formed signature over a base, the latest step first, with its environment. the types,
the inhabitants and the tests are typed over the earlier declarations only. a body is typed over the
earlier declarations and one variable for each member of its block. all of them are uniform in the
universe parameters of the step. -/
inductive Staged (E : VEnv) : List Stage → VEnv → Prop
  | nil : Staged E [] E
  | block {S : List Stage} {B B' : VEnv} {n : Nat} {members : List Member} :
    Staged E S B →
    (∀ m ∈ members, B.IsType n [] m.type) →
    (∀ m ∈ members, B.HasType n [] m.witness m.type) →
    (∀ m ∈ members, B.HasType n (members.map Member.type) m.body m.type) →
    declare B (members.map (Member.declaration n)) = some B' →
    Staged E (.block n members :: S) B'
  | fact {S : List Stage} {B B' : VEnv} {h : Name} {n : Nat} {b : VExpr} :
    Staged E S B → B.IsType n [] (isTrue b) → B.addConst h ⟨n, isTrue b⟩ = some B' →
    Staged E (.fact h n b :: S) B'

/-! ## the interpretation at a depth -/

/-- the substitution which gives a list of terms to the first variables. -/
def values (as : List VExpr) : VExpr.Subst := as.foldr (fun a σ => σ.cons a) .id

/-- the iterates of a block over an interpretation of the earlier declarations. the first is the
translated inhabitant. the next is the translated body with the current iterates for the variables. -/
def iterate (s : Assignment) (members : List Member) : Nat → Member → VExpr
  | 0, m => interp s m.witness
  | j + 1, m => (interp s m.body).subst (values (members.map (iterate s members j)))

/-- gives a term to each member of a list. -/
def assign (s : Assignment) (value : Member → VExpr) : List Member → Assignment
  | [] => s
  | m :: ms => (assign s value ms).set m.name (value m)

/-- the assignments at depth `k`: in the order of the declarations, each partial constant has its
iterate with number `k`, and each run fact has some proof of its translation. -/
inductive Unrolled (E : VEnv) (k : Nat) : List Stage → Assignment → Prop
  | nil : Unrolled E k [] .empty
  | block {S : List Stage} {s : Assignment} {n : Nat} {members : List Member} :
    Unrolled E k S s →
    Unrolled E k (.block n members :: S) (assign s (iterate s members k) members)
  | fact {S : List Stage} {s : Assignment} {h : Name} {n : Nat} {b p : VExpr} :
    Unrolled E k S s → E.HasType n [] p (interp s (isTrue b)) →
    Unrolled E k (.fact h n b :: S) (s.set h p)

/-- an evaluator accepts a boolean with a number of unfoldings of partial bodies. it is **adequate**
for a signature if, for each run fact which it accepts with `u` unfoldings, for every `k ≥ u` and
for every interpretation of the earlier declarations at depth `k`, the translated fact is provable in
the base. -/
def Adequate (E : VEnv) (accepts : VExpr → Nat → Prop) (Δ : List Stage) : Prop :=
  ∀ later h n b earlier, Δ = later ++ .fact h n b :: earlier →
    ∀ u, accepts b u → ∀ k, u ≤ k → ∀ s, Unrolled E k earlier s →
      ∃ p, E.HasType n [] p (interp s (isTrue b))

/-! ## the signature as a sequence of inert declarations -/

/-- the names of a list of added constants were not declared before. -/
theorem declare_fresh {B B' : VEnv} : ∀ {cs : List VConstVal}, declare B cs = some B' →
    B ≤ B' ∧ ∀ c ∈ cs, B.constants c.name = none
  | [], h => by cases h; exact ⟨.rfl, nofun⟩
  | c :: cs, h => by
    obtain ⟨B₁, rest, add⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨le, fresh⟩ := declare_fresh rest
    refine ⟨le.trans (addConst_le add), fun d mem => ?_⟩
    cases mem with
    | tail _ mem => exact fresh d mem
    | head =>
      cases found : B.constants c.name with
      | none => rfl
      | some ci =>
        have := le.constants found
        simp [(addConst_inv add).1] at this

/-- constants with types over an extension are further inert declarations. -/
theorem Extends.declare {E B : VEnv} {Δ : List VConstVal} (ext : Extends E Δ B) :
    ∀ {cs : List VConstVal} {B' : VEnv}, (∀ c ∈ cs, c.toVConstant.WF B) →
      LeanTheory.declare B cs = some B' → Extends E (cs ++ Δ) B'
  | [], _, _, h => by cases h; exact ext
  | c :: cs, _, types, h => by
    obtain ⟨B₁, rest, add⟩ := Option.bind_eq_some_iff.1 h
    have wf := (types c (.head _)).mono (declare_fresh rest).1
    exact .cons (ext.declare (fun d mem => types d (.tail _ mem)) rest) wf add

/-- a signature is a sequence of inert declarations. -/
theorem Staged.extends {E B : VEnv} {Δ : List Stage} (h : Staged E Δ B) :
    Extends E (declarations Δ) B := by
  induction h with
  | nil => exact .nil
  | @block S B B' n members _ types _ _ add ih =>
    refine ih.declare (fun c declared => ?_) add
    obtain ⟨m, mem, rfl⟩ := List.mem_map.1 declared
    exact types m mem
  | fact _ type add ih => exact .cons ih type add

/-! ## the iterates are typed -/

/-- closed terms of closed types are a substitution for the context of these types. -/
theorem values_typed {E : VEnv} (base : E.Ordered) {U : Nat} (value type : Member → VExpr) :
    ∀ members : List Member, (∀ m ∈ members, E.HasType U [] (value m) (type m)) →
      Ctx.SubstEq E U [] (values (members.map value)) (values (members.map value))
        (members.map type)
  | [], _ => .nil
  | m :: ms, typed => by
    have here := typed m (.head _)
    obtain ⟨_, formed⟩ := IsDefEq.isType base (Γ := []) trivial here
    refine .cons (values_typed base value type ms fun d mem => typed d (.tail _ mem))
      (formed.weak0 base) ?_
    rw [(formed.closedN base trivial).subst_eq .zero]
    exact here

/-- **each iterate has the translated type**, by the interpretation theorem and substitution. -/
theorem iterate_typed {E B : VEnv} {s : Assignment} (T : Translation B E s) (base : E.Ordered)
    (ordered : B.Ordered) {n : Nat} {members : List Member}
    (witnesses : ∀ m ∈ members, B.HasType n [] m.witness m.type)
    (bodies : ∀ m ∈ members, B.HasType n (members.map Member.type) m.body m.type) (j : Nat) :
    ∀ m ∈ members, E.HasType n [] (iterate s members j m) (interp s m.type) := by
  induction j with
  | zero => exact fun m mem => T.isDefEq base (witnesses m mem)
  | succ j ih =>
    intro m mem
    have body := T.isDefEq base (bodies m mem)
    rw [List.map_map] at body
    have out := IsDefEq.subst base (values_typed base _ (interp s ∘ Member.type) members ih) body
    have closed : m.type.ClosedN := by
      obtain ⟨_, formed⟩ := IsDefEq.isType ordered (Γ := []) trivial (witnesses m mem)
      exact formed.closedN ordered trivial
    rwa [(interp_closed T.closing closed).subst_eq .zero] at out

/-- the terms of a block do not change the translation of an earlier expression. -/
theorem interp_assign {B : VEnv} (s : Assignment) (value : Member → VExpr) {e : VExpr}
    (known : Known B e) : ∀ {members : List Member},
      (∀ m ∈ members, B.constants m.name = none) → interp (assign s value members) e = interp s e
  | [], _ => rfl
  | m :: ms, fresh => by
    rw [assign, interp_set (fresh m (.head _)) known]
    exact interp_assign s value known fun d mem => fresh d (.tail _ mem)

/-- an interpretation of the earlier declarations, with typed terms for a block, is an interpretation
of the declarations with the block. -/
theorem Interpretation.block {E B : VEnv} {Δ : List VConstVal} {s : Assignment}
    (h : Interpretation E Δ s) (n : Nat) (value : Member → VExpr) :
    ∀ {members : List Member}, (∀ m ∈ members, B.constants m.name = none ∧ Known B m.type) →
      (∀ m ∈ members, E.HasType n [] (value m) (interp s m.type)) →
      Interpretation E (members.map (Member.declaration n) ++ Δ) (assign s value members)
  | [], _, _ => h
  | m :: ms, fresh, typed => by
    refine .cons (c := m.declaration n)
      (h.block n value (fun d mem => fresh d (.tail _ mem)) fun d mem => typed d (.tail _ mem)) ?_
    show E.HasType n [] (value m) (interp (assign s value ms) m.type)
    rw [interp_assign s value (fresh m (.head _)).2 fun d mem => (fresh d (.tail _ mem)).1]
    exact typed m (.head _)

/-- every assignment at a depth is an interpretation of the inert declarations. this uses no
evaluator: the proofs of the run facts are part of the assignment. -/
theorem Unrolled.interpretation {E B : VEnv} {k : Nat} {Δ : List Stage} {s : Assignment}
    (h : Unrolled E k Δ s) (staged : Staged E Δ B) (base : E.Ordered) :
    Interpretation E (declarations Δ) s := by
  induction h generalizing B with
  | nil => exact .nil
  | @block S s n members _ ih =>
    cases staged with
    | @block _ B _ _ _ staged types witnesses bodies add =>
      have before := ih staged
      have ordered := staged.extends.ordered base
      have T := before.translation staged.extends base
      refine before.block (B := B) n _ (fun m mem => ⟨?_, ?_⟩)
        (iterate_typed T base ordered witnesses bodies k)
      · exact (declare_fresh add).2 _ (List.mem_map_of_mem (f := Member.declaration n) mem)
      · exact (known_closed ordered (types m mem).choose_spec).1
  | fact _ proof ih =>
    cases staged with
    | fact staged _ _ => exact .cons (ih staged) proof

/-- **theorem 3 of the paper (conservativity by unrolling)**. let the evaluator be adequate for the
signature, and let `k` be at least the number of unfoldings of each run fact. then there is an
assignment at depth `k`, and every such assignment is an interpretation of the signature. -/
theorem unrolling {E B : VEnv} {Δ : List Stage} (base : E.Ordered) (staged : Staged E Δ B)
    {accepts : VExpr → Nat → Prop} (adequate : Adequate E accepts Δ) {k : Nat}
    (deep : ∀ h n b, .fact h n b ∈ Δ → ∃ u, accepts b u ∧ u ≤ k) :
    (∃ s, Unrolled E k Δ s) ∧
      ∀ s, Unrolled E k Δ s → Interpretation E (declarations Δ) s := by
  refine ⟨?_, fun s h => h.interpretation staged base⟩
  clear staged
  induction Δ with
  | nil => exact ⟨_, .nil⟩
  | cons stage Δ ih =>
    obtain ⟨s, before⟩ := ih
      (fun later h n b earlier eq => adequate (stage :: later) h n b earlier (by rw [eq]; rfl))
      fun h n b mem => deep h n b (.tail _ mem)
    cases stage with
    | block n members => exact ⟨_, .block before⟩
    | fact h n b =>
      obtain ⟨u, accepted, le⟩ := deep h n b (.head _)
      obtain ⟨p, proof⟩ := adequate [] h n b Δ rfl u accepted k le s before
      exact ⟨_, .fact before proof⟩

/-- the second half of the theorem: the signature is conservative over the base. -/
theorem unrolling_conservative {E B : VEnv} {Δ : List Stage} (base : E.Ordered)
    (staged : Staged E Δ B) {accepts : VExpr → Nat → Prop} (adequate : Adequate E accepts Δ)
    {k : Nat} (deep : ∀ h n b, .fact h n b ∈ Δ → ∃ u, accepts b u ∧ u ≤ k) (U : Nat) :
    Conservative E B U :=
  have ⟨⟨s, h⟩, all⟩ := unrolling base staged adequate deep
  (all s h).conservative staged.extends base U

end LeanTheory
