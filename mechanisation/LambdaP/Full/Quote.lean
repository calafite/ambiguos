/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.PlainReadback

/-!
# the decoding of plain signatures

a runtime value of a plain observation type is the retained tree of a constructor tree, and the
tags determine the constructors. so one function decodes every value, and the constructor tree is
recovered exactly.
-/

namespace LambdaP.Full

variable {S : Signature}

/-- the family, member and constructor of a tag. -/
def untag (t : Nat) : Nat × Nat × Nat :=
  let outer := decode t t
  let inner := decode outer.1 outer.1
  (inner.1, inner.2, outer.2)

/-- decoding a tag recovers its three numbers. -/
theorem untag_tag (f j c : Nat) : untag (tag f j c) = (f, j, c) := by
  have outer : decode (tag f j c) (tag f j c) = (code f j, c) :=
    decode_code (code f j) c (tag f j c) (code_bound _ _)
  have inner : decode (code f j) (code f j) = (f, j) := decode_code _ _ _ (code_bound _ _)
  unfold untag
  rw [outer]
  dsimp only
  rw [inner]

/-- the tree of constructors and literals which a runtime value is the retained tree of, for a
signature without parameters. the flag reads a field tuple instead of a tree. -/
def quoteVal : Bool → Val → Tm
  | false, .lit n => .lit n
  | false, .con t fs => .con (untag t).1 (untag t).2.1 (untag t).2.2 .nil (quoteVal true fs)
  | true, .nil => .nil
  | true, .pair w rest => .cons (quoteVal false w) (quoteVal true rest)
  | _, _ => .nil

/-- what is proved at each index of constructor trees: a typed tree is read back from its
retained tree, and so is a typed field tuple whose fields are all retained. -/
def QuoteClaim (S : Signature) : Option (List Bool) → Tm → Prop
  | none, a => (∃ T, Typed S a T) → ∀ v, retainedTree S a = some v → quoteVal false v = a
  | some marks, a => (∀ m ∈ marks, m = true) → (∃ es b, Judg S [] (.fields a es b)) →
      ∀ e v, eraseWith S totalName Layout.openVars (.fields marks) a = some e →
        e.toVal = some v → quoteVal true v = a

/-- **a typed constructor tree of a plain signature is read back from its retained tree.** -/
theorem CtorTree.quote (plain : ∀ f F, S.families f = some F → F.Plain) {m a}
    (h : CtorTree S m a) : QuoteClaim S m a := by
  induction h with
  | lit =>
    intro _ v hv
    obtain ⟨e, he, hw⟩ := retainedTree_eq hv
    simp only [erase, eraseWith, Option.some.injEq] at he
    subst he
    simp only [Expr.toVal, Option.some.injEq] at hw
    subst hw
    rfl
  | @con f j c p a F M C foundS member ctor tree ih =>
    intro ⟨T, ty⟩ v hv
    have plainF := plain f F foundS
    obtain ⟨dp, da⟩ := ty.conInv foundS member ctor
    rw [plainF.1] at dp
    have hp : p = .nil := dp.fields_nil
    subst hp
    obtain ⟨e, he, hw⟩ := retainedTree_eq hv
    obtain ⟨e', he', rfl⟩ := erase_con_inv foundS member ctor he
    simp only [Expr.toVal, Option.map_eq_some_iff] at hw
    obtain ⟨v', hv', rfl⟩ := hw
    have all : ∀ m ∈ C.args.map Arg.kept, m = true := by
      intro m hm
      obtain ⟨arg, harg, rfl⟩ := List.mem_map.mp hm
      exact (((plainF.2 M (List.mem_of_getElem? member)).2 C (List.mem_of_getElem? ctor)).2 arg
        harg).kept
    have back := ih all ⟨_, _, da⟩ e' v' he' hv'
    simp only [quoteVal, untag_tag, back]
  | nil =>
    intro _ _ e v he hv
    simp only [eraseWith, Option.some.injEq] at he
    subst he
    simp only [Expr.toVal, Option.some.injEq] at hv
    subst hv
    rfl
  | @keep marks x rest tx tr ihx ihr =>
    intro all ⟨es, b, d⟩ e v he hv
    cases d with
    | cons dx drest =>
      obtain ⟨e₁, e₂, he₁, he₂, rfl⟩ := erase_fields_cons_inv he
      obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := toVal_pair hv
      have hx : retainedTree S x = some v₁ := by simp [retainedTree, he₁, hv₁]
      have back₁ := ihx ⟨_, dx⟩ v₁ hx
      have back₂ := ihr (fun m hm => all m (List.mem_cons_of_mem _ hm)) ⟨_, _, drest⟩ e₂ v₂ he₂
        hv₂
      simp only [quoteVal, back₁, back₂]
  | @skip marks x rest tr ihr =>
    intro all _ _ _ _ _
    cases all false (List.mem_cons_self ..)

/-- **a decoding for every plain signature**: a constructor tree is the decoding of its retained
tree, so the decoding is convertible to the tree. -/
theorem plain_decoding (plain : ∀ f F, S.families f = some F → F.Plain) (A : Tm) :
    Decoding S A (quoteVal false) := by
  intro C v tree ty rt
  rw [tree.quote plain ⟨A, ty⟩ v rt]
  exact .reflexive ty

/-- **adequacy of erasure for plain programs with the decoding of their runtime values**, given
the realisation of erasure: a closed erasable term at an observation type, whose erasure runs to
a value, is convertible to the constructor tree which the value is the retained tree of. -/
theorem Ordered.plain_adequate_quote {P : Program} (sig : Ordered P.sig)
    (plain : ∀ f F, P.sig.families f = some F → F.Plain) (R : Runtime)
    (real : Realisation P R) (runs : P.Runs R) {A u v e steps unfoldings}
    (obs : Observation P.sig A) (ty : Typed P.sig u A) (erasable : Erasable P.sig u)
    (he : erase P.sig u = some e) (ev : Eval R .nil e steps unfoldings v) :
    Equal P.sig u (quoteVal false v) A :=
  sig.plain_adequate plain R real runs obs ty erasable he ev _ (plain_decoding plain A)

end LambdaP.Full
