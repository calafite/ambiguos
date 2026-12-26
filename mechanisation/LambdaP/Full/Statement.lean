/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PureKernel
import LambdaP.Full.Structural

/-!
# the canonicity and adequacy theorem, as stated in the paper

the theorem on the pure target has two parts. the kernel part says that the target is consistent,
has disjoint constructors and has canonicity at data types. the adequacy part says that a closed
erasable term at an observation type, whose erasure runs to a value, is convertible to the
decoding of that value. this file defines the notions the statement uses and states it for a
signature with a runtime.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime}

/-- reads a runtime value back from erased code made of constructors, literals and tuples. -/
def _root_.LambdaP.Expr.toVal : Expr → Option Val
  | .lit n => some (.lit n)
  | .con tag fields => (fields.toVal).map (.con tag)
  | .nil => some .nil
  | .pair head tail => do return .pair (← head.toVal) (← tail.toVal)
  | _ => none

/-- the tree of retained tags and literals of a constructor tree, when the erasure of the term is
made of constructors and literals only. -/
def retainedTree (S : Signature) (t : Tm) : Option Val :=
  (erase S t).bind Expr.toVal

/-- an observation type: a closed type, convertible to the literals or to a member of a family,
every retained field of which is again of this kind in the preceding field context, along every
finite path. -/
def Observation (S : Signature) (A : Tm) : Prop :=
  (∃ i, Judg S [] (.typed A (.sort i))) ∧ FirstOrderWith S false [] A

/-- constructor trees: literals and constructors whose retained fields are constructor trees.
omitted fields are arbitrary terms. the index `none` is a tree, and `some marks` is a field spine
read with the marks of the constructor. -/
inductive CtorTree (S : Signature) : Option (List Bool) → Tm → Prop where
  | lit {n} : CtorTree S none (.lit n)
  | con {f j c p a F M C} : S.families f = some F → F.members[j]? = some M →
      M.ctors[c]? = some C → CtorTree S (some (C.args.map Arg.kept)) a →
      CtorTree S none (.con f j c p a)
  | nil : CtorTree S (some []) .nil
  | keep {marks x rest} : CtorTree S none x → CtorTree S (some marks) rest →
      CtorTree S (some (true :: marks)) (.cons x rest)
  | skip {marks x rest} : CtorTree S (some marks) rest →
      CtorTree S (some (false :: marks)) (.cons x rest)

/-- a decoding at a type: the term decoded from the retained tree of a typed constructor tree is
convertible to that tree. -/
def Decoding (S : Signature) (A : Tm) (quote : Val → Tm) : Prop :=
  ∀ C v, CtorTree S none C → Typed S C A → retainedTree S C = some v → Equal S (quote v) C A

/-- **adequacy of erasure** for a program with a runtime environment which runs it: a closed
erasable term at an observation type, whose erasure runs to a value, is convertible to the
decoding of the value. -/
def Adequate (P : Program) (R : Runtime) : Prop :=
  P.Runs R → ∀ {A u v e steps unfoldings}, Observation P.sig A → Typed P.sig u A →
    Erasable P.sig u → erase P.sig u = some e → Eval R .nil e steps unfoldings v →
    ∀ quote, Decoding P.sig A quote → Equal P.sig u (quote v) A

/-- **realisation of erasure**: a successful run of the erasure of a closed erasable term returns
a realiser of the term at its interpretation. this is the closed case of the lemma on realisation
of the paper, for a runtime environment which runs the program. -/
def Realisation (P : Program) (R : Runtime) : Prop :=
  P.Runs R → ∀ {A u e steps unfoldings v}, Typed P.sig u A → Erasable P.sig u →
    erase P.sig u = some e → Eval R .nil e steps unfoldings v →
    (meaningOf P.sig R A).real u v

/-- **the theorem of the paper on the pure target** for a program with a runtime environment: the
kernel claims and adequacy of erasure. -/
structure PureTheorem (P : Program) (R : Runtime) : Prop where
  /-- consistency, disjoint constructors and canonicity at data types. -/
  kernel : PureKernel P.sig
  /-- adequacy of erasure at observation types. -/
  adequacy : Adequate P R

end LambdaP.Full
