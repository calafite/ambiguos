/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Fixed
import LambdaP.Full.PlainExamples

/-!
# the source calculus: stages, partial constants and run facts

a signature is a pure base and a finite list of stages, the newest first. a stage is a total
definition, a structurally recursive block, a mutual partial block or one run fact. the list below
a stage is its prefix, and the length of the prefix is the number of the stage.

the judgement has every rule of the pure target over the tables of the signature and the two new
rules of the paper. it has no rule which unfolds a partial constant and none which reduces a run
proof. the evaluator and the scope of a run fact are parameters, collected in `Calculus`. the
calculus of the paper is the instance `strict`. the parameters are used by the corollary which
varies the evaluator and by the proposition on cyclic run facts.
-/

set_option autoImplicit false

namespace LambdaP.Full.Stages

open LambdaP.Full.PlainExamples

/-- one constant of a mutual partial block: its name, type, witness and runtime body. -/
structure Partial where
  name : Nat
  type : Tm
  witness : Tm
  body : Tm

/-- one stage after the pure base. -/
inductive Stage where
  /-- an acyclic total definition. -/
  | total (name : Nat) (type body : Tm)
  /-- a structurally recursive block, justified by the recursor. -/
  | block (B : Block) (types : Nat → Tm)
  /-- a mutual partial block. -/
  | partials (members : List Partial)
  /-- one run fact: a closed boolean and an evaluation budget. -/
  | fact (boolean : Tm) (budget : Nat)

/-- the stages of a signature, the newest first. -/
abbrev Stages := List Stage

/-- the pure base: a pure program and the runtime tables of its atomic primitives. -/
structure Base where
  program : Program
  tables : Nat → Val → Option Val

/-- the constructor `True`. -/
abbrev truth : Tm := .con 0 0 1 .nil .nil

/-- the constructor `False`. -/
abbrev falsity : Tm := .con 0 0 0 .nil .nil

/-- the runtime value of `True`. -/
abbrev trueValue : Val := .con (tag 0 0 1) .nil

/-- the partial constant of a name in one block. -/
def member (M : List Partial) (p : Nat) : Option Partial := M.find? fun d => d.name == p

/-- the partial constants of a signature. -/
def opaques : Stages → Nat → Option Partial
  | [], _ => none
  | .partials M :: r, p => (member M p).or (opaques r p)
  | _ :: r, p => opaques r p

/-- the runtime name of a constant: a partial constant stays a partial name. -/
def runtimeName (r : Stages) (g : Nat) : Name :=
  if (opaques r g).isSome then .part g else totalName g

/-- compiles one branch of a structural block, with a choice of runtime names. -/
def branchWith (names : Nat → Name) (B : Block) (S : Signature) (F : Family) (j c : Nat)
    (C : Ctor) : Option Expr := do
  let method ← B.methods.get (F.methodIndex j c)
  let marks := C.args.map Arg.kept ++ (recursives [] 0 C.args).map (fun r => r.2.2.1)
  let body ← methodBody marks method
  eraseWith S names (B.layout C.args) .term body

/-- the runtime body of one member of a structural block, with a choice of runtime names. -/
def runtimeWith (names : Nat → Name) (B : Block) (S : Signature) (F : Family) (j : Nat)
    (M : Member) : Option Expr := do
  let branches ← M.ctors.zipIdx.mapM fun (C, c) => branchWith names B S F j c C
  return abstractions ((B.fixed.filter Prod.fst).length + 1)
    (.case (.var 0) (caseTable B.family j branches))

/-- adds a definition with its kernel body and its runtime code. -/
def _root_.LambdaP.Full.Program.addTotal (P : Program) (names : Nat → Name) (g : Nat)
    (A body : Tm) : Program :=
  ⟨P.sig.define g A body, fun h =>
    if h = g then eraseWith P.sig names .openVars .term body else P.bodies h⟩

/-- adds a structural block with its kernel terms and its runtime clauses. -/
def _root_.LambdaP.Full.Program.addBlock (P : Program) (names : Nat → Name) (B : Block)
    (F : Family) (types : Nat → Tm) : Program :=
  F.members.zipIdx.foldl (fun Q (M, j) =>
    ⟨Q.sig.define (B.first + j) (types j) (B.kernel j M),
      fun g => if g = B.first + j then runtimeWith names B P.sig F j M else Q.bodies g⟩) P

/-- the total part of a signature: families, primitives, transparent definitions and their
runtime code. partial blocks and run facts add nothing to it. -/
def load (B : Base) : Stages → Program
  | [] => B.program
  | .total g A body :: r => (load B r).addTotal (runtimeName r) g A body
  | .block Bl types :: r =>
    match (load B r).sig.families Bl.family with
    | some F => (load B r).addBlock (runtimeName r) Bl F types
    | none => load B r
  | .partials _ :: r => load B r
  | .fact _ _ :: r => load B r

/-- the erasure of a source term. -/
def sourceCode (B : Base) (r : Stages) (t : Tm) : Option Expr :=
  eraseWith (load B r).sig (runtimeName r) .openVars .term t

/-- the runtime body of a partial constant is the erasure of its body, not of its witness. it is
erased where the names of its block are in scope. -/
def partialCode (B : Base) : Stages → Nat → Option Expr
  | [], _ => none
  | .partials M :: r, p =>
    match member M p with
    | some d => sourceCode B (.partials M :: r) d.body
    | none => partialCode B r p
  | _ :: r, p => partialCode B r p

/-- the erased runtime environment of a signature. the higher-order primitives are those of the
base, so their bodies mention no partial constant. -/
def machine (B : Base) (r : Stages) : Runtime where
  globals
    | .total i => if i % 2 = 0 then (load B r).bodies (i / 2) else (load B r).recursor (i / 2)
    | .part p => partialCode B r p
    | .aux _ _ => none
  delta := B.tables
  higher := B.program.entry

/-- fact `i` of a signature, with the prefix before it. the number of a stage is the length of its
prefix. -/
inductive HasFact : Stages → Nat → Stages → Tm → Nat → Prop
  | here {r b budget} : HasFact (.fact b budget :: r) r.length r b budget
  | there {st r i earlier b budget} : HasFact r i earlier b budget →
      HasFact (st :: r) i earlier b budget

/-- a run fact is an earlier stage than the declaration which uses it, and its number is the
length of its prefix. -/
theorem HasFact.lt {r earlier : Stages} {i budget : Nat} {b : Tm}
    (h : HasFact r i earlier b budget) : i < r.length ∧ earlier.length = i := by
  induction h with
  | here => exact ⟨by simp, rfl⟩
  | there _ ih => exact ⟨by simp only [List.length_cons]; omega, ih.2⟩

/-- what the calculus takes from outside: the evaluator of closed erased code, with its steps and
partial unfoldings, and the signature in which each run fact is checked. -/
structure Calculus where
  run : Runtime → Expr → Nat → Nat → Val → Prop
  scope : Stages → Nat → Stages → Tm → Nat → Prop

/-- the calculus of the paper: strict evaluation, and a run fact is checked in its prefix. -/
def strict : Calculus := ⟨fun R e s u v => Eval R .nil e s u v, HasFact⟩

variable (K : Calculus) (B : Base)

/-- **typing and conversion of the source calculus.** the rules of the pure target over the total
tables of the signature, then T-Partial and T-ByRun. -/
inductive Judge : Stages → Ctx → Form → Prop where
  -- spines
  | nil {r Γ base} : Judge r Γ (.fields .nil [] base)
  | cons {r Γ a s e es base} : Judge r Γ (.typed a (e.type.subst base)) →
      Judge r Γ (.fields s es (if e.binds then Sub.cons a base else base)) →
      Judge r Γ (.fields (.cons a s) (e :: es) base)
  | nilEq {r Γ base} : Judge r Γ (.fieldsEqual .nil .nil [] base)
  | consEq {r Γ a a' s s' e es base} : Judge r Γ (.equal a a' (e.type.subst base)) →
      Judge r Γ (.fieldsEqual s s' es (if e.binds then Sub.cons a base else base)) →
      Judge r Γ (.fieldsEqual (.cons a s) (.cons a' s') (e :: es) base)
  -- core typing
  | var {r Γ n A} : Lookup Γ n A → Judge r Γ (.typed (.var n) A)
  | sort {r Γ i} : Judge r Γ (.typed (.sort i) (.sort (i + 1)))
  | pi {r Γ k A B i j} : Judge r Γ (.typed A (.sort i)) → Judge r (A :: Γ) (.typed B (.sort j)) →
      Judge r Γ (.typed (.pi k A B) (.sort (max i j)))
  | lam {r Γ k A b B i j} : Judge r Γ (.typed A (.sort i)) → Judge r (A :: Γ) (.typed B (.sort j)) →
      Judge r (A :: Γ) (.typed b B) → Judge r Γ (.typed (.lam k A b) (.pi k A B))
  | app {r Γ k f a A B} : Judge r Γ (.typed f (.pi k A B)) → Judge r Γ (.typed a A) →
      Judge r Γ (.typed (.app k f a) (B.inst a))
  | letE {r Γ k A a b B i} : Judge r Γ (.typed A (.sort i)) → Judge r Γ (.typed a A) →
      Judge r (A :: Γ) (.typed b B) → Judge r Γ (.typed (.letE k A a b) (B.inst a))
  | void {r Γ} : Judge r Γ (.typed .void (.sort 0))
  | abort {r Γ A e i} : Judge r Γ (.typed A (.sort i)) → Judge r Γ (.typed e .void) →
      Judge r Γ (.typed (.abort A e) A)
  | id {r Γ A x y i} : Judge r Γ (.typed A (.sort i)) → Judge r Γ (.typed x A) →
      Judge r Γ (.typed y A) → Judge r Γ (.typed (.id A x y) (.sort i))
  | refl {r Γ A x i} : Judge r Γ (.typed A (.sort i)) → Judge r Γ (.typed x A) →
      Judge r Γ (.typed (.refl A x) (.id A x x))
  | jElim {r Γ A x P d y q i j} : Judge r Γ (.typed A (.sort i)) → Judge r Γ (.typed x A) →
      Judge r Γ (.typed y A) → Judge r Γ (.typed q (.id A x y)) →
      Judge r Γ (.typed P (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))) →
      Judge r Γ (.typed d (.app true (.app true P x) (.refl A x))) →
      Judge r Γ (.typed (.jElim A x P d y q) (.app true (.app true P y) q))
  -- literals
  | litTy {r Γ} : Judge r Γ (.typed .litTy (.sort 0))
  | lit {r Γ v} : Judge r Γ (.typed (.lit v) .litTy)
  -- primitives
  | prim {r Γ o p a i} : (load B r).sig.primitives o = some p →
      Judge r Γ (.fields a (bound p.args) blank) → Judge r p.args.reverse (.typed p.result (.sort i)) →
      Judge r Γ (.typed (.prim o a) (p.result.instSpine a))
  -- definitions
  | const {r Γ g A body i} : (load B r).sig.definitions g = some (A, body) → A.Scoped 0 → body.Scoped 0 →
      Judge r [] (.typed A (.sort i)) →
      Judge r [] (.typed body A) → Judge r Γ (.typed (.const g) A)
  -- **T-Partial**: a partial constant is an opaque inhabitant of its declared type
  | partialConst {r Γ p d} : opaques r p = some d → Judge r Γ (.typed (.const p) d.type)
  -- **T-ByRun**: the fact is an earlier stage, and its boolean is checked and run in its prefix
  | byRun {r Γ i earlier b budget e steps unfoldings} : K.scope r i earlier b budget →
      Judge earlier [] (.typed b boolType) → b.Scoped 0 →
      sourceCode B earlier b = some e →
      K.run (machine B earlier) e steps unfoldings trueValue → steps ≤ budget →
      Judge r Γ (.typed (.byRun i) (.id boolType b truth))
  -- families. the premises type only what precedes the family: a recursive
  -- field is checked through its domains and indices, never as a whole.
  | data {r Γ f F j M p ix} {level : Ctx → Tm → Nat} :
      (load B r).sig.families f = some F → F.members[j]? = some M →
      Judge r Γ (.fields p (bound F.params) blank) →
      Judge r Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
      F.Targets →
      (∀ before t after, F.params = before ++ t :: after →
        Judge r before.reverse (.typed t (.sort (level before.reverse t)))) →
      (∀ Δ t, Declared F Δ t → level (Δ.reverse ++ F.params.reverse) t ≤ F.level) →
      (∀ Δ t, Declared F Δ t → Judge r (Δ.reverse ++ F.params.reverse)
        (.typed t (.sort (level (Δ.reverse ++ F.params.reverse) t)))) →
      (∀ Δ N is, IndexUse F Δ N is → Judge r (Δ.reverse ++ F.params.reverse)
        (.fields is (bound N.indices) (F.base Δ))) →
      Judge r Γ (.typed (.data f j p ix) (.sort F.level))
  | con {r Γ f F j M c C p a} : (load B r).sig.families f = some F → F.members[j]? = some M →
      M.ctors[c]? = some C →
      Judge r Γ (.fields p (bound F.params) blank) →
      Judge r Γ (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank)) →
      Judge r Γ (.typed (.data f j p (resultIndices f F C p a)) (.sort F.level)) →
      Judge r Γ (.typed (.con f j c p a) (.data f j p (resultIndices f F C p a)))
  | elim {r Γ f F j M p ms hs ix s l motive} : (load B r).sig.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judge r Γ (.fields p (bound F.params) blank) →
      Judge r Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judge r Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judge r Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
      Judge r Γ (.typed s (.data f j p ix)) →
      Judge r Γ (.typed (.elim f j p ms hs ix s) (.app true (apps motive [] ix) s))
  -- conversion of types
  | conv {r Γ t A B i} : Judge r Γ (.typed t A) → Judge r Γ (.equal A B (.sort i)) →
      Judge r Γ (.typed t B)
  -- equivalence
  | reflexive {r Γ t A} : Judge r Γ (.typed t A) → Judge r Γ (.equal t t A)
  | symm {r Γ t u A} : Judge r Γ (.equal t u A) → Judge r Γ (.equal u t A)
  | trans {r Γ t u v A} : Judge r Γ (.equal t u A) → Judge r Γ (.equal u v A) →
      Judge r Γ (.equal t v A)
  | convEq {r Γ t u A B i} : Judge r Γ (.equal t u A) → Judge r Γ (.equal A B (.sort i)) →
      Judge r Γ (.equal t u B)
  -- congruence
  | piCong {r Γ k A A' B B' i j} : Judge r Γ (.equal A A' (.sort i)) →
      Judge r (A :: Γ) (.equal B B' (.sort j)) →
      Judge r Γ (.equal (.pi k A B) (.pi k A' B') (.sort (max i j)))
  | lamCong {r Γ k A A' b b' B i j} : Judge r Γ (.equal A A' (.sort i)) →
      Judge r (A :: Γ) (.typed B (.sort j)) → Judge r (A :: Γ) (.equal b b' B) →
      Judge r Γ (.equal (.lam k A b) (.lam k A' b') (.pi k A B))
  | appCong {r Γ k f f' a a' A B} : Judge r Γ (.equal f f' (.pi k A B)) →
      Judge r Γ (.equal a a' A) → Judge r Γ (.equal (.app k f a) (.app k f' a') (B.inst a))
  | letCong {r Γ k A A' a a' b b' B i} : Judge r Γ (.equal A A' (.sort i)) →
      Judge r Γ (.equal a a' A) → Judge r (A :: Γ) (.equal b b' B) →
      Judge r Γ (.equal (.letE k A a b) (.letE k A' a' b') (B.inst a))
  | abortCong {r Γ A A' e e' i} : Judge r Γ (.equal A A' (.sort i)) →
      Judge r Γ (.equal e e' .void) → Judge r Γ (.equal (.abort A e) (.abort A' e') A)
  | idCong {r Γ A A' x x' y y' i} : Judge r Γ (.equal A A' (.sort i)) →
      Judge r Γ (.equal x x' A) → Judge r Γ (.equal y y' A) →
      Judge r Γ (.equal (.id A x y) (.id A' x' y') (.sort i))
  | reflCong {r Γ A A' x x' i} : Judge r Γ (.equal A A' (.sort i)) → Judge r Γ (.equal x x' A) →
      Judge r Γ (.equal (.refl A x) (.refl A' x') (.id A x x))
  | jCong {r Γ A A' x x' P P' d d' y y' q q' i j} : Judge r Γ (.equal A A' (.sort i)) →
      Judge r Γ (.equal x x' A) → Judge r Γ (.equal y y' A) → Judge r Γ (.equal q q' (.id A x y)) →
      Judge r Γ (.equal P P' (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))) →
      Judge r Γ (.equal d d' (.app true (.app true P x) (.refl A x))) →
      Judge r Γ (.equal (.jElim A x P d y q) (.jElim A' x' P' d' y' q')
        (.app true (.app true P y) q))
  | primCong {r Γ o p a a' i} : (load B r).sig.primitives o = some p →
      Judge r Γ (.fieldsEqual a a' (bound p.args) blank) →
      Judge r p.args.reverse (.typed p.result (.sort i)) →
      Judge r Γ (.equal (.prim o a) (.prim o a') (p.result.instSpine a))
  | dataCong {r Γ f F j M p p' ix ix'} : (load B r).sig.families f = some F → F.members[j]? = some M →
      Judge r Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judge r Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)) →
      Judge r Γ (.typed (.data f j p ix) (.sort F.level)) →
      Judge r Γ (.equal (.data f j p ix) (.data f j p' ix') (.sort F.level))
  | conCong {r Γ f F j M c C p p' a a'} : (load B r).sig.families f = some F → F.members[j]? = some M →
      M.ctors[c]? = some C →
      Judge r Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judge r Γ (.fieldsEqual a a' (entries f F.params.length 0 C.args) (p.spineSub blank)) →
      Judge r Γ (.typed (.data f j p (resultIndices f F C p a)) (.sort F.level)) →
      Judge r Γ (.equal (.con f j c p a) (.con f j c p' a')
        (.data f j p (resultIndices f F C p a)))
  | elimCong {r Γ f F j M p p' ms ms' hs hs' ix ix' s s' l motive} : (load B r).sig.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judge r Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judge r Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judge r Γ (.fieldsEqual hs hs' (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judge r Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)) →
      Judge r Γ (.equal s s' (.data f j p ix)) →
      Judge r Γ (.equal (.elim f j p ms hs ix s) (.elim f j p' ms' hs' ix' s')
        (.app true (apps motive [] ix) s))
  -- computation
  | beta {r Γ k A b B a i j} : Judge r Γ (.typed A (.sort i)) →
      Judge r (A :: Γ) (.typed B (.sort j)) → Judge r (A :: Γ) (.typed b B) →
      Judge r Γ (.typed a A) → Judge r Γ (.equal (.app k (.lam k A b) a) (b.inst a) (B.inst a))
  | zeta {r Γ k A a b B i} : Judge r Γ (.typed A (.sort i)) → Judge r Γ (.typed a A) →
      Judge r (A :: Γ) (.typed b B) → Judge r Γ (.equal (.letE k A a b) (b.inst a) (B.inst a))
  | jRefl {r Γ A x P d y A' x'} : Judge r Γ (.typed (.jElim A x P d y (.refl A' x'))
        (.app true (.app true P y) (.refl A' x'))) →
      Judge r Γ (.typed d (.app true (.app true P y) (.refl A' x'))) →
      Judge r Γ (.equal (.jElim A x P d y (.refl A' x')) d
        (.app true (.app true P y) (.refl A' x')))
  | litCaseBranch {r Γ P bs d v body T} : bs.IsBranches → Judge r Γ (.typed (.litCase P bs d (.lit v)) T) →
      bs.find v = some body → Judge r Γ (.typed body T) →
      Judge r Γ (.equal (.litCase P bs d (.lit v)) body T)
  | litCaseFallback {r Γ P bs d v T} : bs.IsBranches → Judge r Γ (.typed (.litCase P bs d (.lit v)) T) →
      bs.find v = none → Judge r Γ (.typed d T) →
      Judge r Γ (.equal (.litCase P bs d (.lit v)) d T)
  | primCompute {r Γ o p a out i} : (load B r).sig.primitives o = some p → p.lookup a = some out →
      a.Scoped 0 → out.Scoped 0 → a.IsSpine →
      Judge r Γ (.fields a (bound p.args) blank) →
      Judge r p.args.reverse (.typed p.result (.sort i)) →
      Judge r Γ (.typed out (p.result.instSpine a)) →
      Judge r Γ (.equal (.prim o a) out (p.result.instSpine a))
  | unfold {r Γ g A body i} : (load B r).sig.definitions g = some (A, body) → A.Scoped 0 → body.Scoped 0 →
      Judge r [] (.typed A (.sort i)) →
      Judge r [] (.typed body A) → Judge r Γ (.equal (.const g) body A)
  | iota {r Γ f F j M c C p ms hs ix p' a method T} : (load B r).sig.families f = some F →
      F.members[j]? = some M → M.ctors[c]? = some C →
      hs.get (F.methodIndex j c) = some method → p.IsSpine → a.IsSpine →
      Judge r Γ (.typed (.elim f j p ms hs ix (.con f j c p' a)) T) →
      Judge r Γ (.typed (elimReduct f F C p ms hs a method) T) →
      Judge r Γ (.equal (.elim f j p ms hs ix (.con f j c p' a))
        (elimReduct f F C p ms hs a method) T)
  -- literal case
  | litCase {r Γ P bs d s i} : bs.IsBranches → Judge r Γ (.typed P (.pi true .litTy (.sort i))) →
      (∀ v body, bs.find v = some body → Judge r Γ (.typed body (.app true P (.lit v)))) →
      (∀ v, bs.find v = none → Judge r Γ (.typed d (.app true P (.lit v)))) →
      Judge r Γ (.typed s .litTy) →
      Judge r Γ (.typed (.litCase P bs d s) (.app true P s))
  | litCaseCong {r Γ P P' bs bs' d d' s s' i} : bs.IsBranches → bs'.IsBranches → Judge r Γ (.equal P P' (.pi true .litTy (.sort i))) →
      (∀ v, (bs.find v).isSome = (bs'.find v).isSome) →
      (∀ v body body', bs.find v = some body → bs'.find v = some body' →
        Judge r Γ (.equal body body' (.app true P (.lit v)))) →
      (∀ v, bs.find v = none → Judge r Γ (.equal d d' (.app true P (.lit v)))) →
      Judge r Γ (.equal s s' .litTy) →
      Judge r Γ (.equal (.litCase P bs d s) (.litCase P' bs' d' s') (.app true P s))
  -- a source case is typed as the recursor with the same arguments, and is equal to it
  | split {r Γ f F j M p ms hs ix s l motive} : (load B r).sig.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judge r Γ (.fields p (bound F.params) blank) →
      Judge r Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judge r Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judge r Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
      Judge r Γ (.typed s (.data f j p ix)) →
      Judge r Γ (.typed (.split f j p ms hs ix s) (.app true (apps motive [] ix) s))
  | splitCong {r Γ f F j M p p' ms ms' hs hs' ix ix' s s' l motive} : (load B r).sig.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judge r Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judge r Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judge r Γ (.fieldsEqual hs hs' (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judge r Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)) →
      Judge r Γ (.equal s s' (.data f j p ix)) →
      Judge r Γ (.equal (.split f j p ms hs ix s) (.split f j p' ms' hs' ix' s')
        (.app true (apps motive [] ix) s))
  | splitElim {r Γ f j p ms hs ix s T} : Judge r Γ (.typed (.split f j p ms hs ix s) T) →
      Judge r Γ (.typed (.elim f j p ms hs ix s) T) →
      Judge r Γ (.equal (.split f j p ms hs ix s) (.elim f j p ms hs ix s) T)
  -- a higher-order primitive of the base abbreviates the application of its definition
  | call {r Γ g ks a T} : (load B r).sig.operations g = some ks → a.Fits ks →
      Judge r Γ (.typed (apps (.const g) ks a) T) → Judge r Γ (.typed (.call g ks a) T)
  | callCong {r Γ g ks a a' T} : (load B r).sig.operations g = some ks → a.Fits ks → a'.Fits ks →
      Judge r Γ (.equal (apps (.const g) ks a) (apps (.const g) ks a') T) →
      Judge r Γ (.equal (.call g ks a) (.call g ks a') T)
  | callApps {r Γ g ks a T} : (load B r).sig.operations g = some ks → a.Fits ks →
      Judge r Γ (.typed (apps (.const g) ks a) T) →
      Judge r Γ (.equal (.call g ks a) (apps (.const g) ks a) T)

/-- the source code of a boolean run returns true within the budget. -/
def Succeeds (r : Stages) (b : Tm) (budget steps unfoldings : Nat) : Prop :=
  ∃ e, sourceCode B r b = some e ∧ K.run (machine B r) e steps unfoldings trueValue ∧
    steps ≤ budget

/-- a name used by no earlier declaration. -/
def Fresh (r : Stages) (g : Nat) : Prop :=
  (load B r).sig.definitions g = none ∧ opaques r g = none

/-- the checks of the pure base: a pure program with the booleans, and runtime tables which are
restrictions of the kernel tables. -/
structure Base.Formed (B : Base) : Prop where
  pure : Pure B.program
  booleans : B.program.sig.families 0 = some boolFamily
  tables : ∀ o v w, B.tables o v = some w → ∃ p a out, B.program.sig.primitives o = some p ∧
    Canonical B.program.sig true a v ∧ p.lookup a = some out ∧
    Canonical B.program.sig false out w

/-- a closed term with a closed type, checked in a prefix. -/
def Checked (r : Stages) (A t : Tm) : Prop :=
  (∃ i, Judge K B r [] (.typed A (.sort i))) ∧ Judge K B r [] (.typed t A)

/-- erasability of a source term, and the code which it gives. -/
def Runnable (r : Stages) (t : Tm) : Prop :=
  Erasable (load B r).sig t ∧ (sourceCode B r t).isSome = true

/-- **well-formed stratified signatures.** each stage is checked in its prefix. the types and the
witnesses of a partial block are checked before the names of the block are in scope. the bodies are
checked with these names as opaque constants. -/
inductive WellFormed : Stages → Prop where
  | base : B.Formed → WellFormed []
  | total {r g A t} : WellFormed r → Fresh B r g → Checked K B r A t → Runnable B r t →
      WellFormed (.total g A t :: r)
  | block {r Bl types F} : WellFormed r → (load B r).sig.families Bl.family = some F →
      (∀ j M, F.members[j]? = some M → Fresh B r (Bl.first + j) ∧
        Checked K B r (types j) (Bl.kernel j M) ∧
        Erasable (load B r).sig (Bl.kernel j M) ∧
        (runtimeWith (runtimeName r) Bl (load B r).sig F j M).isSome = true) →
      WellFormed (.block Bl types :: r)
  | partials {r M} : WellFormed r → (M.map Partial.name).Nodup →
      (∀ d ∈ M, Fresh B r d.name) →
      (∀ d ∈ M, Checked K B r d.type d.witness) →
      (∀ d ∈ M, Judge K B (.partials M :: r) [] (.typed d.body d.type)) →
      (∀ d ∈ M, Runnable B r d.witness ∧ Runnable B (.partials M :: r) d.body) →
      WellFormed (.partials M :: r)
  | fact {r b budget steps unfoldings} : WellFormed r →
      Judge K B r [] (.typed b boolType) → b.Scoped 0 → Erasable (load B r).sig b →
      Succeeds K B r b budget steps unfoldings →
      WellFormed (.fact b budget :: r)

/-- the calculus of the paper is conservative over its base at a signature: every closed type of
the base with an inhabitant in the signature has one in the base. -/
def Conservative (r : Stages) : Prop :=
  ∀ A, (∃ i, Judg B.program.sig [] (.typed A (.sort i))) →
    (∃ t, Judge K B r [] (.typed t A)) → ∃ t, Judg B.program.sig [] (.typed t A)

end LambdaP.Full.Stages
