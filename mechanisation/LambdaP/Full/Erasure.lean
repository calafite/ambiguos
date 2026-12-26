/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Declarations

/-!
# erasing marked syntax

a variable stands for code at any further depth. a missing entry means a
discarded binder. this lets a clause substitute calls at the occurrences of
the induction variables, even inside a closure.
-/

namespace LambdaP.Full

/-- total declarations and recursors use disjoint global names. -/
def totalName (g : Nat) : Name := .total (2 * g)

/-- the recursor of one member of a mutual family. -/
def recName (f j : Nat) : Name := .total (2 * code f j + 1)

/-- code for each source variable under any number of fresh runtime binders. -/
abbrev Layout := Nat → Nat → Option Expr

/-- free variables in the same order as the source. -/
def Layout.openVars : Layout := fun i n => some (.var (i + n))

/-- adds one source binder and shifts older code if it is retained. -/
def Layout.push (ρ : Layout) (keep : Bool) : Layout
  | 0, n => if keep then some (.var n) else none
  | i + 1, n => ρ i (if keep then n + 1 else n)

/-- gives the newest source variable the code at a position of the environment, or no code. no
runtime binder is added. -/
def Layout.place (ρ : Layout) (position : Option Nat) : Layout
  | 0, n => position.map fun i => .var (i + n)
  | i + 1, n => ρ i n

/-- the older variables under a number of new entries of the environment. -/
def Layout.under (ρ : Layout) (count : Nat) : Layout := fun i n => ρ i (count + n)

/-- the number of retained fields preceding a field, also its position in
the runtime environment of the branch. -/
def retained (args : List Arg) : Nat := (args.filter Arg.kept).length

/-- a binder of a clause: its mark, and its position in the environment if it has code. -/
abbrev Binder := Bool × Option Nat

/-- the binders of the clause of a constructor in a source case. a retained field has its position in
the tuple. a recursion hypothesis has no code, since a source case makes no recursive call. -/
def clauseBinders (args : List Arg) : List Binder :=
  (args.zipIdx.map fun (a, i) =>
    (a.kept, if a.kept then some (retained (args.take i)) else none)) ++
  (recursives [] 0 args).map fun r => (r.2.2.1, none)

/-- the clauses of a source case on one member, in the order of the methods: the tag, the number of
retained fields and the binders. a constructor of another member has no clause. -/
def Family.clauses (f : Nat) (F : Family) (j : Nat) : List (Option (Nat × Nat × List Binder)) :=
  F.constructors.map fun (m, c, C) =>
    if m = j then some (tag f j c, retained C.args, clauseBinders C.args) else none

/-- the ways in which a spine contributes to erased code. a clause has at least one binder left. -/
inductive Output where
  | term
  | fields (marks : List Bool)
  | methods (head : Expr)
  | branches (fallback : Expr)
  | clauses (rest : List (Option (Nat × Nat × List Binder)))
  | clause (binder : Binder) (rest : List Binder)

/-- the mode for the body of a clause under the binders which are left. -/
def Output.body : List Binder → Output
  | [] => .term
  | b :: bs => .clause b bs

/-- translates the retained part of a term. failure signals a reference to
a missing variable or a malformed spine. -/
def eraseWith (S : Signature) (names : Nat → Name) (ρ : Layout) (mode : Output) :
    Tm → Option Expr
  | .var i => ρ i 0
  | .sort _ | .pi .. | .void | .id .. | .refl .. | .litTy | .byRun _ | .data .. => some .unit
  | .lam true _ b =>
      match mode with
      | .clause x xs => eraseWith S names (ρ.place x.2) (.body xs) b
      | _ => .lam <$> eraseWith S names (ρ.push true) .term b
  | .lam false _ b =>
      match mode with
      | .clause x xs => eraseWith S names (ρ.place x.2) (.body xs) b
      | _ => eraseWith S names (ρ.push false) .term b
  | .app true f a => .app <$> eraseWith S names ρ .term f <*> eraseWith S names ρ .term a
  | .app false f _ => eraseWith S names ρ .term f
  | .letE true _ a b =>
      .letE <$> eraseWith S names ρ .term a <*> eraseWith S names (ρ.push true) .term b
  | .letE false _ _ b => eraseWith S names (ρ.push false) .term b
  | .abort .. => some .trap
  | .jElim _ _ _ d _ _ => .jay <$> eraseWith S names ρ .term d
  | .lit n => some (.lit n)
  | .litCase _ bs d s => do
      let fallback ← eraseWith S names ρ .term d
      return .case (← eraseWith S names ρ .term s)
        (← eraseWith S names ρ (.branches fallback) bs)
  | .prim o a => .prim o <$> eraseWith S names ρ .term a
  | .const g => some (.glob (names g))
  | .call g ks a => .hprim g <$> eraseWith S names ρ (.fields ks) a
  | .con f j c _ a => do
      let F ← S.families f
      let M ← F.members[j]?
      let C ← M.ctors[c]?
      return .con (tag f j c) (← eraseWith S names ρ (.fields (C.args.map Arg.kept)) a)
  | .elim f j _ _ hs _ s =>
      .app <$> eraseWith S names ρ (.methods (.glob (recName f j))) hs <*>
        eraseWith S names ρ .term s
  | .split f j _ _ hs _ s => do
      let F ← S.families f
      return .case (← eraseWith S names ρ .term s)
        (← eraseWith S names ρ (.clauses (F.clauses f j)) hs)
  | .nil =>
      match mode with
      | .term | .fields [] => some .nil
      | .methods h => some h
      | .branches d => some (.dflt d)
      | .clauses [] => some .noalt
      | _ => none
  | .cons a rest =>
      match mode with
      | .term => .pair <$> eraseWith S names ρ .term a <*> eraseWith S names ρ .term rest
      | .fields (true :: ks) =>
          .pair <$> eraseWith S names ρ .term a <*> eraseWith S names ρ (.fields ks) rest
      | .fields (false :: ks) => eraseWith S names ρ (.fields ks) rest
      | .methods h => do
          let x ← eraseWith S names ρ .term a
          eraseWith S names ρ (.methods (.app h x)) rest
      | .clauses (none :: cs) => eraseWith S names ρ (.clauses cs) rest
      | .clauses (some (t, n, bs) :: cs) =>
          if (methodBody (bs.map Prod.fst) a).isSome then
            .alt t <$> eraseWith S names (ρ.under n) (.body bs) a <*>
              eraseWith S names ρ (.clauses cs) rest
          else none
      | _ => none
  | .branch v b rest =>
      match mode with
      | .branches d =>
          .alt v <$> eraseWith S names ρ .term b <*> eraseWith S names ρ (.branches d) rest
      | _ => none

/-- a spine stops at anything other than a member, so erasure depends on the families only. -/
theorem eraseWith_families {S T : Signature} {names : Nat → Name}
    (fam : T.families = S.families) (ρ : Layout) (m : Output) (t : Tm) :
    eraseWith T names ρ m t = eraseWith S names ρ m t := by
  induction t generalizing ρ m
  case lam k _ _ _ ih => cases k <;> cases m <;> simp only [eraseWith, ih]
  case app k _ _ ihf iha => cases k <;> simp only [eraseWith, ihf, iha]
  case letE k _ _ _ _ iha ihb => cases k <;> simp only [eraseWith, iha, ihb]
  case nil => cases m <;> simp only [eraseWith]
  case cons iha iht =>
    rcases m with _ | (_ | ⟨k, ks⟩) | _ | _ | (_ | ⟨_ | _, _⟩) | _
    all_goals first
      | (cases k <;> simp only [eraseWith, iha, iht])
      | simp only [eraseWith, iha, iht]
  case branch iha iht => cases m <;> simp only [eraseWith, iha, iht]
  all_goals simp only [eraseWith, *]

/-- erasure before conversion, with all free variables available. -/
def erase (S : Signature) (t : Tm) : Option Expr :=
  eraseWith S totalName .openVars .term t

/-- check each discarded binder locally, including inside subterms that will
themselves be discarded. the test uses only retained occurrences in its body. -/
def Erasable (S : Signature) : Tm → Prop
  | .lam k A b => Erasable S A ∧ Erasable S b ∧
      (k = false → (eraseWith S totalName (Layout.openVars.push false) .term b).isSome = true)
  | .letE k A a b => Erasable S A ∧ Erasable S a ∧ Erasable S b ∧
      (k = false → (eraseWith S totalName (Layout.openVars.push false) .term b).isSome = true)
  | .pi _ a b | .app _ a b | .abort a b | .refl a b | .data _ _ a b | .con _ _ _ a b
  | .cons a b | .branch _ a b => Erasable S a ∧ Erasable S b
  | .id a x y => Erasable S a ∧ Erasable S x ∧ Erasable S y
  | .jElim a x p d y q =>
      Erasable S a ∧ Erasable S x ∧ Erasable S p ∧ Erasable S d ∧ Erasable S y ∧ Erasable S q
  | .litCase p bs d s => Erasable S p ∧ Erasable S bs ∧ Erasable S d ∧ Erasable S s
  | .prim _ a | .call _ _ a => Erasable S a
  | .elim _ _ p ms hs ix s | .split _ _ p ms hs ix s =>
      Erasable S p ∧ Erasable S ms ∧ Erasable S hs ∧ Erasable S ix ∧ Erasable S s
  | _ => True

/-- wraps an expression in a given number of abstractions. -/
def abstractions : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => .lam (abstractions n e)

/-- applies a function to successive binders, oldest first. -/
def applyVars (e : Expr) (offset : Nat) : Nat → Expr
  | 0 => e
  | n + 1 => applyVars (.app e (.var (offset + n))) offset n

/-- recursive arguments are called with retained fixed arguments, then the
child. a functional child adds one lambda per retained domain binder. -/
def childCall (names : Nat → Name) (fixed fields position j arity depth : Nat) : Expr :=
  let offset := depth + arity
  let major := applyVars (.var (position + offset)) 0 arity
  let head := applyVars (.glob (names j)) (offset + fields + 1) fixed
  abstractions arity (.app head major)

/-- a call for each induction hypothesis in order. a dropped hypothesis has
no runtime expression. -/
def calls (names : Nat → Name) (fixed : Nat) (args : List Arg) :
    List (Nat → Option Expr) :=
  (recursives [] 0 args).map fun (position, _, k, tele, j, _) depth =>
    if k then some (childCall names fixed (retained args) (retained (args.take position))
      j (tele.filter Prod.fst).length depth) else none

/-- a recursor applies the method to all retained fields and then all
retained hypotheses. -/
def recBranch (f : Nat) (F : Family) (j c : Nat) (C : Ctor) : Expr :=
  let fixed := F.constructors.length
  let n := retained C.args
  let method : Expr := .var (n + 1 + (fixed - 1 - F.methodIndex j c))
  let fields := (List.range n).map Expr.var
  let children := (calls (recName f) fixed C.args).filterMap (· 0)
  (fields ++ children).foldl Expr.app method

/-- builds a case table in constructor order. -/
def caseTable (f j : Nat) (branches : List Expr) : Expr :=
  branches.zipIdx.foldr (fun (b, c) rest => .alt (tag f j c) b rest) .noalt

/-- the total recursor global takes all methods and the major premise. -/
def recBody (f : Nat) (F : Family) (j : Nat) (M : Member) : Expr :=
  let branches := M.ctors.zipIdx.map fun (C, c) => recBranch f F j c C
  abstractions (F.constructors.length + 1) (.case (.var 0) (caseTable f j branches))

end LambdaP.Full
