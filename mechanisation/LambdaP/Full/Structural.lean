/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Erasure

/-!
# structural blocks

one simultaneous elimination supplies both the kernel terms and the runtime
clauses. a clause uses the fields in tuple order and replaces the induction
variables by code, leaving additional method arguments in the result.
-/

namespace LambdaP.Full

/-- the parameters, motives and methods live under the fixed binders.
member names are consecutive, starting at the first global. -/
structure Block where
  first : Nat
  family : Nat
  fixed : List (Bool × Tm)
  params : Tm
  motives : Tm
  methods : Tm

/-- the kernel term for one member. indices are erased binders and the
major premise is retained. -/
def Block.kernel (B : Block) (j : Nat) (M : Member) : Tm :=
  let n := M.indices.length
  let indices := substTele (B.params.spineSub blank) 0 (M.indices.map fun t => (false, t))
  let major := Tm.data B.family j (B.params.rename (· + n)) (varSpine n 0)
  let move := fun t : Tm => t.rename (· + (n + 1))
  lams B.fixed (lams indices (.lam true major
    (.elim B.family j (move B.params) (move B.motives) (move B.methods)
      (varSpine n 1) (.var 0))))

/-- a field has its runtime position in the tuple, independent of later
fields. discarded fields have no position. -/
def fieldSlots (args : List Arg) : List (Nat → Option Expr) :=
  args.zipIdx.map fun (a, i) n =>
    if a.kept then some (.var (retained (args.take i) + n)) else none

/-- constructs the layout for a clause. fixed binders precede the major
premise and the fields. only the kernel sees the induction variable binders. -/
def Block.layout (B : Block) (args : List Arg) : Layout :=
  let fixed := B.fixed.foldl (fun ρ d => Layout.push ρ d.1) (fun _ _ => none)
  let n := (B.fixed.filter Prod.fst).length
  let children := calls (fun j => totalName (B.first + j)) n args
  let slots := (fieldSlots args ++ children).reverse
  fun i depth =>
    match slots[i]? with
    | some slot => slot depth
    | none => fixed (i - slots.length) (depth + retained args + 1)

/-- compiles a method at the occurrences of its recursive calls. -/
def Block.branch (B : Block) (S : Signature) (F : Family) (j c : Nat) (C : Ctor) :
    Option Expr := do
  let method ← B.methods.get (F.methodIndex j c)
  let marks := C.args.map Arg.kept ++ (recursives [] 0 C.args).map (fun r => r.2.2.1)
  let body ← methodBody marks method
  eraseWith S totalName (B.layout C.args) .term body

/-- the runtime body takes the retained fixed arguments and the major. -/
def Block.runtime (B : Block) (S : Signature) (F : Family) (j : Nat) (M : Member) :
    Option Expr := do
  let branches ← M.ctors.zipIdx.mapM fun (C, c) => B.branch S F j c C
  return abstractions ((B.fixed.filter Prod.fst).length + 1)
    (.case (.var 0) (caseTable B.family j branches))

/-- kernel and runtime tables for definitions already checked. -/
structure Program where
  sig : Signature
  bodies : Nat → Option Expr

/-- extends both tables with kernel terms and the clauses obtained from them. -/
def Program.block (P : Program) (B : Block) (F : Family) (types : Nat → Tm) : Program :=
  F.members.zipIdx.foldl (fun Q (M, j) =>
    ⟨Q.sig.define (B.first + j) (types j) (B.kernel j M),
      fun g => if g = B.first + j then B.runtime P.sig F j M else Q.bodies g⟩) P

/-- every member is checked in the same prefix. the runtime check tests
discarded occurrences after inserting the calls. -/
def Block.Checked (B : Block) (S : Signature) (F : Family) (types : Nat → Tm) : Prop :=
  S.families B.family = some F ∧
  ∀ j M, F.members[j]? = some M → S.definitions (B.first + j) = none ∧
    DefinitionChecked S (types j) (B.kernel j M) ∧ Erasable S (B.kernel j M) ∧
    (B.runtime S F j M).isSome = true

/-- checked stages of a pure program, including the runtime bodies. -/
inductive Pure : Program → Prop where
  | empty : Pure ⟨.empty, fun _ => none⟩
  | family {P f F} : Pure P → P.sig.families f = none → F.Checked P.sig →
      Pure ⟨P.sig.family f F, P.bodies⟩
  | operation {P o p} : Pure P → P.sig.primitives o = none → p.Checked P.sig →
      Pure ⟨P.sig.operation o p, P.bodies⟩
  | define {P g A body e} : Pure P → P.sig.definitions g = none →
      DefinitionChecked P.sig A body → Erasable P.sig body → erase P.sig body = some e →
      Pure ⟨P.sig.define g A body, insertAt P.bodies g e⟩
  | block {P B F types} : Pure P → B.Checked P.sig F types → Pure (P.block B F types)
  /-- a higher-order primitive abbreviates an earlier acyclic definition, whose runtime body is the
  erasure of its kernel body. -/
  | higher {P g ks A body e} : Pure P → P.sig.operations g = none →
      P.sig.definitions g = some (A, body) → (methodBody ks body).isSome = true →
      P.bodies g = some e → erase P.sig body = some e → Pure ⟨P.sig.callable g ks, P.bodies⟩

/-- the code under a given number of abstractions. -/
def underLams : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .lam e => underLams n e
  | _, _ => none

/-- the code under generated abstractions. -/
theorem underLams_abstractions (n : Nat) (e : Expr) : underLams n (abstractions n e) = some e := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- the runtime body of a higher-order primitive: the code of its definition under the binders of
the retained arguments. -/
def Program.entry (P : Program) (g : Nat) : Expr :=
  ((P.sig.operations g).bind fun ks =>
    (P.bodies g).bind (underLams (ks.count true))).getD .trap

/-- the code of every definition which can be called abstracts its retained arguments. -/
def Program.Callable (P : Program) : Prop :=
  ∀ g ks, P.sig.operations g = some ks →
    ∃ e, P.bodies g = some (abstractions (ks.count true) e)

/-- a runtime for a pure program gives declarations their derived bodies,
recursors their global cases, atomic primitives restrictions of their tables, and higher-order
primitives the bodies of their definitions under the arguments. -/
structure Program.Runs (P : Program) (R : Runtime) : Prop where
  definitions : ∀ g, R.globals (totalName g) = P.bodies g
  recursors : ∀ f j, R.globals (recName f j) = do
    let F ← P.sig.families f
    let M ← F.members[j]?
    return recBody f F j M
  primitives : ∀ o p, P.sig.primitives o = some p → p.Restriction P.sig (R.delta o)
  higher : ∀ g ks e, P.sig.operations g = some ks →
    P.bodies g = some (abstractions (ks.count true) e) → R.higher g = e

/-- decodes the pair of numbers with a bound on the low bits to read. -/
def decode : Nat → Nat → Nat × Nat
  | 0, n => (0, n / 2)
  | fuel + 1, n =>
      if n % 2 = 0 then (0, n / 2)
      else let (a, b) := decode fuel (n / 2); (a + 1, b)

/-- the numerical code bounds the number of low bits. -/
theorem code_bound (a b : Nat) : a ≤ code a b := by
  induction a <;> simp only [code] <;> omega

/-- decoding reads both components of a sufficiently bounded code. -/
theorem decode_code (a b fuel : Nat) (h : a ≤ fuel) : decode fuel (code a b) = (a, b) := by
  induction a generalizing fuel with
  | zero => cases fuel <;> simp [decode, code]
  | succ a ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          rw [code, decode, ite_eq_right (by omega), show (2 * code a b + 1) / 2 = code a b by omega,
            ih fuel (by omega)]

/-- the recursor at an encoded name, when declared. -/
def Program.recursor (P : Program) (n : Nat) : Option Expr := do
  let (f, j) := decode n n
  let F ← P.sig.families f
  let M ← F.members[j]?
  return recBody f F j M

/-- a runtime from any choice of restrictions of the atomic tables. -/
def Program.machine (P : Program) (δ : Nat → Val → Option Val) : Runtime :=
  ⟨fun name => match name with
    | .total i => if i % 2 = 0 then P.bodies (i / 2) else P.recursor (i / 2)
    | _ => none, δ, P.entry⟩

/-- the generated environment has the required bodies. -/
theorem Program.runs (P : Program) (δ : Nat → Val → Option Val)
    (ok : ∀ o p, P.sig.primitives o = some p → p.Restriction P.sig (δ o)) :
    P.Runs (P.machine δ) where
  definitions := by intro g; simp [machine, totalName]
  recursors := by
    intro f j
    simp only [machine, recName]
    rw [ite_eq_right (by omega), show (2 * code f j + 1) / 2 = code f j by omega]
    unfold recursor
    rw [decode_code _ _ _ (code_bound _ _)]
  primitives := ok
  higher := by
    intro g ks e found body
    simp only [machine, entry, found, body, Option.bind_some, underLams_abstractions,
      Option.getD_some]

end LambdaP.Full
