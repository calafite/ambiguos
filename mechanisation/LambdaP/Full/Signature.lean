/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Syntax

/-!
# signatures: mutual indexed families, primitives and definitions

a family is a mutual block with uniform parameters. a constructor has a
telescope of ordinary arguments and recursive fields. domains and indices may
depend on parameters and earlier ordinary arguments, never on a recursive
field. this file also computes the types of motives, methods and recursion
hypotheses, and the reducts of the eliminator.
-/

namespace LambdaP.Full

/-- one argument of a constructor. -/
inductive Arg where
  /-- an ordinary argument, typed over the parameters and earlier ordinary
  arguments. -/
  | ordinary (kept : Bool) (type : Tm)
  /-- a recursive field `Π(z : Δ). D member params indices`. -/
  | recursive (kept : Bool) (tele : List (Bool × Tm)) (member : Nat) (indices : Tm)

/-- a constructor: its arguments and the indices of its result, typed over the
parameters and the ordinary arguments. -/
structure Ctor where
  args : List Arg
  result : Tm

/-- one family of a mutual block. -/
structure Member where
  indices : List Tm
  ctors : List Ctor

/-- a mutual block of strictly positive families. -/
structure Family where
  params : List Tm
  level : Nat
  members : List Member

/-- the part of canonical syntax used to select a primitive equation.
a constructor retains its three names and fields. -/
inductive Skeleton where
  | lit (n : Nat)
  | con (f j c : Nat) (fields : Skeleton)
  | nil
  | cons (head tail : Skeleton)

/-- read a tree or tuple without inspecting uniform parameters. -/
def Tm.skeleton : Tm → Option Skeleton
  | .lit n => some (.lit n)
  | .con f j c _ a => a.skeleton.map (.con f j c)
  | .nil => some .nil
  | .cons h t => do return .cons (← h.skeleton) (← t.skeleton)
  | _ => none

/-- an atomic primitive: a closed telescope of arguments, a result type and a
table on spines of canonical trees. -/
structure Primitive where
  args : List Tm
  result : Tm
  table : Skeleton → Option Tm

/-- kernel equations and reduction consult the same tree. -/
def Primitive.lookup (p : Primitive) (a : Tm) : Option Tm :=
  a.skeleton.bind p.table

/-- the pure signature. a definition has a type and a kernel body. a higher-order primitive is a
definition which may be called with all its arguments, and `operations` gives their marks. -/
structure Signature where
  families : Nat → Option Family
  primitives : Nat → Option Primitive
  definitions : Nat → Option (Tm × Tm)
  operations : Nat → Option (List Bool)

/-- one entry of a telescope: its mark, its type and whether later entries may
refer to it. -/
structure Entry where
  kept : Bool
  type : Tm
  binds : Bool

/-- a telescope whose entries all bind. -/
def bound (types : List Tm) : List Entry := types.map fun t => ⟨true, t, true⟩

/-- the spine of the `n` variables starting at `offset`, outermost first. -/
def varSpine : Nat → Nat → Tm
  | 0, _ => .nil
  | n + 1, offset => .cons (.var (offset + n)) (varSpine n offset)

/-- applies a function to the members of a spine, keeping each argument as its
mark says. missing marks keep the argument. -/
def apps (f : Tm) : List Bool → Tm → Tm
  | k :: ks, .cons a s => apps (.app k f a) ks s
  | [], .cons a s => apps (.app true f a) [] s
  | _, _ => f

/-- a product over a marked telescope. -/
def pis : List (Bool × Tm) → Tm → Tm
  | (k, a) :: rest, body => .pi k a (pis rest body)
  | [], body => body

/-- an abstraction over a marked telescope. -/
def lams : List (Bool × Tm) → Tm → Tm
  | (k, a) :: rest, body => .lam k a (lams rest body)
  | [], body => body

/-- strips one binder for each mark, checking the marks: the binders of a method, or those of a
higher-order primitive. -/
def methodBody : List Bool → Tm → Option Tm
  | [], body => some body
  | k :: ks, .lam k' _ b => if k = k' then methodBody ks b else none
  | _, _ => none

/-- a renaming under several binders. -/
def Ren.upN : Nat → Ren → Ren
  | 0, r => r
  | n + 1, r => Ren.up (Ren.upN n r)

/-- a substitution under several binders. -/
def Sub.upN : Nat → Sub → Sub
  | 0, σ => σ
  | n + 1, σ => Sub.up (Sub.upN n σ)

/-- renames the `t`th entry of a telescope under its `t` predecessors. -/
def renameTele (r : Ren) : Nat → List (Bool × Tm) → List (Bool × Tm)
  | _, [] => []
  | t, (k, a) :: rest => (k, a.rename (Ren.upN t r)) :: renameTele r (t + 1) rest

/-- substitutes the `t`th entry of a telescope under its `t` predecessors. -/
def substTele (σ : Sub) : Nat → List (Bool × Tm) → List (Bool × Tm)
  | _, [] => []
  | t, (k, a) :: rest => (k, a.subst (Sub.upN t σ)) :: substTele σ (t + 1) rest

/-- the type of an argument over the parameters and earlier ordinary
arguments. `ordinals` counts the latter. -/
def Arg.type (family : Nat) (parameters ordinals : Nat) : Arg → Tm
  | .ordinary _ t => t
  | .recursive _ tele member indices =>
      pis tele (.data family member (varSpine parameters (ordinals + tele.length)) indices)

/-- the mark of an argument. -/
def Arg.kept : Arg → Bool
  | .ordinary k _ => k
  | .recursive k _ _ _ => k

/-- whether later types may refer to the argument. -/
def Arg.isOrdinary : Arg → Bool
  | .ordinary _ _ => true
  | .recursive _ _ _ _ => false

/-- the telescope of a constructor. -/
def entries (family parameters : Nat) : Nat → List Arg → List Entry
  | _, [] => []
  | ordinals, a :: rest =>
      ⟨a.kept, a.type family parameters ordinals, a.isOrdinary⟩ ::
        entries family parameters (if a.isOrdinary then ordinals + 1 else ordinals) rest

/-- extends a substitution with the ordinary members of a field spine. -/
def fieldSub : List Entry → Tm → Sub → Sub
  | e :: es, .cons a s, σ => fieldSub es s (if e.binds then Sub.cons a σ else σ)
  | _, _, σ => σ

/-- the indices of a constructed value. -/
def resultIndices (family : Nat) (F : Family) (C : Ctor) (params fields : Tm) : Tm :=
  C.result.subst
    (fieldSub (entries family F.params.length 0 C.args) fields (params.spineSub blank))

/-- the renaming from the scope of a declaration (parameters and ordinary
arguments) into a scope which also binds the recursive fields and has `extra`
variables between the parameters and the fields. the flags describe the earlier
arguments, innermost first. -/
def skip : List Bool → Nat → Ren
  | [], extra => fun i => i + extra
  | true :: flags, extra => Ren.up (skip flags extra)
  | false :: flags, extra => fun i => skip flags extra i + 1

/-- the type of the motive of one member over the parameters. -/
def motiveType (family : Nat) (F : Family) (member : Nat) (M : Member) (level : Nat) : Tm :=
  let n := M.indices.length
  pis (M.indices.map fun t => (true, t))
    (.pi true (.data family member (varSpine F.params.length n) (varSpine n 0)) (.sort level))

/-- the telescope of motives. the `m`th is moved over the `m` earlier ones. -/
def motiveTele (family : Nat) (F : Family) (level : Nat) : Nat → List Member → List Entry
  | _, [] => []
  | m, M :: rest =>
      ⟨true, (motiveType family F m M level).rename (· + m), true⟩ ::
        motiveTele family F level (m + 1) rest

/-- the types of the field binders of a method. -/
def fieldBinders (family parameters motives : Nat) :
    List Bool → Nat → List Arg → List (Bool × Tm)
  | _, _, [] => []
  | flags, ordinals, a :: rest =>
      (a.kept, (a.type family parameters ordinals).rename (skip flags motives)) ::
        fieldBinders family parameters motives (a.isOrdinary :: flags)
          (if a.isOrdinary then ordinals + 1 else ordinals) rest

/-- the recursive fields of a constructor with their positions and the flags of
the earlier arguments. -/
def recursives : List Bool → Nat → List Arg →
    List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm)
  | _, _, [] => []
  | flags, position, .ordinary _ _ :: rest => recursives (true :: flags) (position + 1) rest
  | flags, position, .recursive k tele member indices :: rest =>
      (position, flags, k, tele, member, indices) ::
        recursives (false :: flags) (position + 1) rest

/-- the types of the recursion hypotheses of a method. `done` counts the
hypotheses already bound. -/
def hypothesisBinders (motives fields : Nat) :
    Nat → List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm) → List (Bool × Tm)
  | _, [] => []
  | done, (position, flags, k, tele, member, indices) :: rest =>
      let n := tele.length
      let move : Ren := fun i => skip flags motives i + (fields - position) + done
      let motive : Tm := .var (n + done + fields + (motives - 1 - member))
      let field : Tm := .var (n + done + (fields - 1 - position))
      (k, pis (renameTele move 0 tele)
          (.app true (apps motive [] (indices.rename (Ren.upN n move)))
            (apps field (tele.map Prod.fst) (varSpine n 0)))) ::
        hypothesisBinders motives fields (done + 1) rest

/-- the type of the method of a constructor, over the parameters and all
motives. -/
def methodType (family : Nat) (F : Family) (member ctor : Nat) (C : Ctor) : Tm :=
  let parameters := F.params.length
  let motives := F.members.length
  let fields := C.args.length
  let recs := recursives [] 0 C.args
  let flags := (C.args.map Arg.isOrdinary).reverse
  let total := recs.length
  pis (fieldBinders family parameters motives [] 0 C.args)
    (pis (hypothesisBinders motives fields 0 recs)
      (.app true
        (apps (.var (total + fields + (motives - 1 - member))) []
          (C.result.rename fun i => skip flags motives i + total))
        (.con family member ctor (varSpine parameters (total + fields + motives))
          (varSpine fields total))))

/-- the constructors of a block with their members and numbers. -/
def Family.constructors (F : Family) : List (Nat × Nat × Ctor) :=
  (F.members.zipIdx.map fun (M, m) => M.ctors.zipIdx.map fun (C, c) => (m, c, C)).flatten

/-- the telescope of methods. none refers to another. -/
def methodTele (family : Nat) (F : Family) : List Entry :=
  F.constructors.map fun (m, c, C) => ⟨true, methodType family F m c C, false⟩

/-- the member of a spine at a position. -/
def Tm.get : Tm → Nat → Option Tm
  | .cons h _, 0 => some h
  | .cons _ t, n + 1 => t.get n
  | _, _ => none

/-- the position of the method of a constructor in the method spine. -/
def Family.methodIndex (F : Family) (member ctor : Nat) : Nat :=
  ((F.members.take member).map fun M => M.ctors.length).sum + ctor

/-- the recursion hypotheses of a computation step. -/
def hypotheses (family : Nat) (params motives methods : Tm) (base : Sub) (fields : Tm) :
    List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm) → List Entry → Tm
  | [], _ => .nil
  | (position, _, _, tele, member, indices) :: rest, es =>
      let n := tele.length
      let σ := fieldSub (es.take position) fields base
      let shifted : Tm → Tm := fun t => t.rename (· + n)
      let field := (fields.get position).getD .nil
      .cons
        (lams (substTele σ 0 tele)
          (.elim family member (shifted params) (shifted motives) (shifted methods)
            (indices.subst (Sub.upN n σ))
            (apps (shifted field) (tele.map Prod.fst) (varSpine n 0))))
        (hypotheses family params motives methods base fields rest es)

/-- the reduct of the eliminator at a constructor. -/
def elimReduct (family : Nat) (F : Family) (C : Ctor) (params motives methods fields
    method : Tm) : Tm :=
  let es := entries family F.params.length 0 C.args
  let recs := recursives [] 0 C.args
  apps (apps method (C.args.map Arg.kept) fields) (recs.map fun r => r.2.2.1)
    (hypotheses family params motives methods (params.spineSub blank) fields recs es)

end LambdaP.Full
