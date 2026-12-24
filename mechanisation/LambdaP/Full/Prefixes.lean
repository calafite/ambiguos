/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Structural
import LambdaP.Full.Generation

/-!
# weakening along signature extensions
-/

namespace LambdaP.Full

/-- all tables preserve entries of the earlier signature. -/
structure Extends (S T : Signature) : Prop where
  families : ∀ {f F}, S.families f = some F → T.families f = some F
  primitives : ∀ {o p}, S.primitives o = some p → T.primitives o = some p
  definitions : ∀ {g d}, S.definitions g = some d → T.definitions g = some d
  operations : ∀ {g ks}, S.operations g = some ks → T.operations g = some ks

variable {S T U : Signature}

/-- extensions compose. -/
theorem Extends.trans (h : Extends S T) (k : Extends T U) : Extends S U :=
  ⟨fun e => k.families (h.families e), fun e => k.primitives (h.primitives e),
    fun e => k.definitions (h.definitions e), fun e => k.operations (h.operations e)⟩

/-- adding a fresh entry preserves lookups. -/
theorem insertAt_old {α : Type} {t : Nat → Option α} {i j a} (b : α) (fresh : t i = none)
    (old : t j = some a) : insertAt t i b j = some a := by
  unfold insertAt
  split
  · subst j; rw [fresh] at old; cases old
  · exact old

/-- adding a fresh family extends a signature. -/
theorem Extends.family {f} (F : Family) (fresh : S.families f = none) :
    Extends S (S.family f F) := ⟨insertAt_old F fresh, id, id, id⟩

/-- adding a fresh operation extends a signature. -/
theorem Extends.operation {o} (p : Primitive) (fresh : S.primitives o = none) :
    Extends S (S.operation o p) := ⟨id, insertAt_old p fresh, id, id⟩

/-- adding a fresh definition extends a signature. -/
theorem Extends.define {g} (A b : Tm) (fresh : S.definitions g = none) :
    Extends S (S.define g A b) := ⟨id, id, insertAt_old (A, b) fresh, id⟩

/-- declaring a fresh higher-order primitive extends a signature. -/
theorem Extends.higher {g} (ks : List Bool) (fresh : S.operations g = none) :
    Extends S (S.callable g ks) := ⟨id, id, id, insertAt_old ks fresh⟩

/-- all judgements persist in an extended signature. -/
theorem Judg.extend {Γ J} (d : Judg S Γ J) (h : Extends S T) : Judg T Γ J := by
  induction d with
  | nil => exact .nil
  | cons _ _ a s => exact .cons a s
  | nilEq => exact .nilEq
  | consEq _ _ a s => exact .consEq a s
  | var v => exact .var v
  | sort => exact .sort
  | pi _ _ a b => exact .pi a b
  | lam _ _ _ a b c => exact .lam a b c
  | app _ _ f a => exact .app f a
  | letE _ _ _ a b c => exact .letE a b c
  | void => exact .void
  | abort _ _ a e => exact .abort a e
  | id _ _ _ a x y => exact .id a x y
  | refl _ _ a x => exact .refl a x
  | jElim _ _ _ _ _ _ a x y q p d => exact .jElim a x y q p d
  | litTy => exact .litTy
  | lit => exact .lit
  | prim o _ _ a t => exact .prim (h.primitives o) a t
  | const g c b _ _ t d => exact .const (h.definitions g) c b t d
  | data f m _ _ valid _ small _ _ p ix pars types uses =>
      exact .data (h.families f) m p ix valid pars small types uses
  | con f m c _ _ _ p a t => exact .con (h.families f) m c p a t
  | elim f m g _ _ _ _ _ p ms hs ix s => exact .elim (h.families f) m g p ms hs ix s
  | split f m g _ _ _ _ _ p ms hs ix s => exact .split (h.families f) m g p ms hs ix s
  | conv _ _ a b => exact .conv a b
  | reflexive _ a => exact .reflexive a
  | symm _ a => exact .symm a
  | trans _ _ a b => exact .trans a b
  | convEq _ _ a b => exact .convEq a b
  | piCong _ _ a b => exact .piCong a b
  | lamCong _ _ _ a b c => exact .lamCong a b c
  | appCong _ _ f a => exact .appCong f a
  | letCong _ _ _ a b c => exact .letCong a b c
  | abortCong _ _ a e => exact .abortCong a e
  | idCong _ _ _ a x y => exact .idCong a x y
  | reflCong _ _ a x => exact .reflCong a x
  | jCong _ _ _ _ _ _ a x y q p d => exact .jCong a x y q p d
  | primCong o _ _ a t => exact .primCong (h.primitives o) a t
  | dataCong f m _ _ _ p ix t => exact .dataCong (h.families f) m p ix t
  | conCong f m c _ _ _ p a t => exact .conCong (h.families f) m c p a t
  | elimCong f m g _ _ _ _ _ p ms hs ix s => exact .elimCong (h.families f) m g p ms hs ix s
  | splitCong f m g _ _ _ _ _ p ms hs ix s => exact .splitCong (h.families f) m g p ms hs ix s
  | beta _ _ _ _ a b c d => exact .beta a b c d
  | zeta _ _ _ a b c => exact .zeta a b c
  | jRefl _ _ a b => exact .jRefl a b
  | splitElim _ _ a b => exact .splitElim a b
  | call o fits _ a => exact .call (h.operations o) fits a
  | callCong o fits fits' _ a => exact .callCong (h.operations o) fits fits' a
  | callApps o fits _ a => exact .callApps (h.operations o) fits a
  | litCaseBranch bs _ e _ a b => exact .litCaseBranch bs a e b
  | litCaseFallback bs _ e _ a b => exact .litCaseFallback bs a e b
  | primCompute o e c d s _ _ _ a t b => exact .primCompute (h.primitives o) e c d s a t b
  | unfold g c b _ _ t d => exact .unfold (h.definitions g) c b t d
  | iota f m c g p s _ _ a b => exact .iota (h.families f) m c g p s a b
  | litCase bs _ _ _ _ p b d s => exact .litCase bs p b d s
  | litCaseCong bs bs' _ e _ _ _ p b d s => exact .litCaseCong bs bs' p e b d s

/-- a checked family remains checked. -/
theorem Family.Checked.extend {F} (d : Family.Checked S F) (h : Extends S T) :
    Family.Checked T F := by
  cases d with
  | intro valid pars small types uses =>
      exact .intro valid (fun a b c e => (pars a b c e).extend h) small
        (fun Δ t e => (types Δ t e).extend h) (fun Δ N ix e => (uses Δ N ix e).extend h)

/-- the checks needed when instantiating a declaration. -/
structure CheckedTables (S : Signature) : Prop where
  family : ∀ {f F}, S.families f = some F → F.Checked S
  arguments : ∀ {o p}, S.primitives o = some p → ∀ before t after,
    p.args = before ++ t :: after → IsType S before.reverse t

/-- declaration checks are available in the final signature. -/
theorem Ordered.checked (h : Ordered S) : CheckedTables S := by
  induction h with
  | empty => exact ⟨fun e => (by cases e), fun e => by cases e⟩
  | @family S f F _ fresh chk ih =>
      have ext := Extends.family F fresh
      constructor
      · intro i I found
        change insertAt _ _ _ _ = _ at found
        unfold insertAt at found
        split at found
        · cases found; exact chk.extend ext
        · exact (ih.family found).extend ext
      · intro o p found a b c e
        obtain ⟨i, d⟩ := ih.arguments found a b c e
        exact ⟨i, d.extend ext⟩
  | @operation S o p _ fresh chk ih =>
      have ext := Extends.operation p fresh
      refine ⟨fun found => (ih.family found).extend ext, ?_⟩
      intro i q found a b c e
      suffices t : IsType S a.reverse b from ⟨t.choose, t.choose_spec.extend ext⟩
      change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · cases found; exact (chk.args a b c e).1
      · exact ih.arguments found a b c e
  | @define S g A b _ fresh _ ih =>
      have ext := Extends.define A b fresh
      refine ⟨fun found => (ih.family found).extend ext, ?_⟩
      intro o p found a t c e
      obtain ⟨i, d⟩ := ih.arguments found a t c e
      exact ⟨i, d.extend ext⟩
  | @higher S g ks _ _ _ fresh _ _ ih =>
      have ext := Extends.higher ks fresh
      refine ⟨fun found => (ih.family found).extend ext, ?_⟩
      intro o p found a t c e
      obtain ⟨i, d⟩ := ih.arguments found a t c e
      exact ⟨i, d.extend ext⟩

/-- adding the simultaneous recursor terms one by one gives an ordered
signature, since each term was already checked before the block. -/
theorem Pure.ordered {P} (d : Pure P) : Ordered P.sig := by
  induction d with
  | empty => exact .empty
  | family _ fresh checked ih => exact .family ih fresh checked
  | operation _ fresh checked ih => exact .operation ih fresh checked
  | define _ fresh checked _ _ ih => exact .define ih fresh checked
  | higher _ fresh found binders _ _ ih => exact .higher ih fresh found binders
  | @block P B F types _ checked ih =>
      unfold Program.block
      suffices ∀ (ms : List Member) (i : Nat) (Q : Program), Ordered Q.sig →
          Extends P.sig Q.sig →
          (∀ n M, ms[n]? = some M → F.members[i + n]? = some M) →
          (∀ j, i ≤ j → Q.sig.definitions (B.first + j) = P.sig.definitions (B.first + j)) →
          Ordered ((ms.zipIdx i).foldl (fun R (M, j) =>
            (⟨R.sig.define (B.first + j) (types j) (B.kernel j M),
              fun g => if g = B.first + j then B.runtime P.sig F j M else R.bodies g⟩ : Program))
              Q).sig by
        exact this F.members 0 P ih ⟨id, id, id, id⟩ (by simp) (fun _ _ => rfl)
      intro ms
      induction ms with
      | nil => exact fun _ _ ord _ _ _ => ord
      | cons M ms rest =>
          intro i Q ord ext part fresh
          have found := part 0 M rfl
          obtain ⟨free, ⟨ca, cb, ⟨l, ty⟩, body⟩, _⟩ := checked.2 i M found
          have unused := (fresh i (Nat.le_refl _)).trans free
          rw [List.zipIdx_cons, List.foldl_cons]
          refine rest (i + 1) _ (.define ord unused
            ⟨ca, cb, ⟨l, ty.extend ext⟩, body.extend ext⟩)
            (ext.trans (.define _ _ unused)) ?_ ?_
          · intro n N h
            rw [show i + 1 + n = i + (n + 1) by omega]
            exact part (n + 1) N h
          · intro j hj
            simp only [Signature.define, insertAt, ite_eq_right (show B.first + j ≠ B.first + i by omega)]
            exact fresh j (by omega)

/-- every higher-order primitive of an ordered signature is one of its definitions. -/
theorem Ordered.called (h : Ordered S) {g : Nat} {ks : List Bool}
    (found : S.operations g = some ks) : (S.definitions g).isSome = true := by
  induction h with
  | empty => cases found
  | family _ _ _ ih => exact ih found
  | operation _ _ _ ih => exact ih found
  | define _ _ _ ih =>
    have old := ih found
    simp only [Signature.define, insertAt]
    split
    · rfl
    · exact old
  | higher _ _ here _ ih =>
    simp only [Signature.callable, insertAt] at found
    split at found
    · subst g
      exact Option.isSome_iff_exists.2 ⟨_, here⟩
    · exact ih found

end LambdaP.Full
