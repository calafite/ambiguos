/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Pure.Erasure
import LambdaP.Pure.Reduction

/-!
# the model

a semantic type is a set of closed terms closed under conversion, together with
the runtime values which realise each of them. the interpretation of types is
defined level by level, a universe referring only to lower levels, and it is a
partial function up to conversion.
-/

namespace LambdaP.Pure

/-- a semantic type. -/
structure Sem where
  good : Tm → Prop
  real : Tm → Val → Prop

/-- every successful run of the expression returns a realiser. -/
def Realises (env : Val) (expr : Expr) (S : Sem) (t : Tm) : Prop :=
  ∀ steps unfoldings value, Eval machine env expr steps unfoldings value → S.real t value

/-- booleans are the two constants. -/
def boolSem : Sem where
  good a := Conv a .tt ∨ Conv a .ff
  real a v := (Conv a .tt ∧ v = .con 1 .nil) ∨ (Conv a .ff ∧ v = .con 0 .nil)

/-- terms convertible to a numeral. -/
inductive NatGood : Tm → Prop where
  | zero {a} : Conv a .zero → NatGood a
  | succ {a n} : Conv a (.succ n) → NatGood n → NatGood a

/-- the runtime form of a numeral. -/
inductive NatReal : Tm → Val → Prop where
  | zero {a} : Conv a .zero → NatReal a (.con 0 .nil)
  | succ {a n v} : Conv a (.succ n) → NatReal n v → NatReal a (.con 1 (.pair v .nil))

/-- natural numbers. -/
def natSem : Sem := ⟨NatGood, NatReal⟩

/-- the empty type. -/
def voidSem : Sem := ⟨fun _ => False, fun _ _ => False⟩

/-- identity: the endpoints convert and the proof converts to reflexivity. -/
def idSem (x y : Tm) : Sem := ⟨fun q => Conv x y ∧ Conv q (.refl x), fun _ _ => True⟩

/-- dependent functions. a kept function is realised by a closure, a function
of a dropped argument by a value which serves every argument. -/
def piSem (kept : Bool) (dom : Sem) (fam : Tm → Sem) : Sem where
  good f := ∀ a, dom.good a → (fam a).good (.app kept f a)
  real f v :=
    match kept with
    | true => ∃ env body, v = .clos env body ∧
        ∀ a w, dom.good a → dom.real a w →
          Realises (.pair w env) body (fam a) (.app true f a)
    | false => ∀ a, dom.good a → (fam a).real (.app false f a) v

/-- well-founded trees. -/
inductive TreeGood (dom : Sem) (fam : Tm → Sem) : Tm → Prop where
  | sup {w a f} : Conv w (.sup a f) → dom.good a →
      (∀ b, (fam a).good b → TreeGood dom fam (.app true f b)) → TreeGood dom fam w

/-- the runtime form of a tree. -/
inductive TreeReal (dom : Sem) (fam : Tm → Sem) : Tm → Val → Prop where
  | sup {w a f va env body} : Conv w (.sup a f) → dom.good a → dom.real a va →
      (∀ b, (fam a).good b → TreeGood dom fam (.app true f b)) →
      (∀ b wb, (fam a).good b → (fam a).real b wb → ∀ steps unfoldings v,
        Eval machine (.pair wb env) body steps unfoldings v →
          TreeReal dom fam (.app true f b) v) →
      TreeReal dom fam w (.con 0 (.pair va (.pair (.clos env body) .nil)))

/-- trees. -/
def treeSem (dom : Sem) (fam : Tm → Sem) : Sem := ⟨TreeGood dom fam, TreeReal dom fam⟩

/-- the interpretation of types at one level, given the lower ones. -/
inductive Interp (level : Nat) (below : (j : Nat) → j < level → Tm → Sem → Prop) :
    Tm → Sem → Prop where
  | bool {A} : Conv A .bool → Interp level below A boolSem
  | nat {A} : Conv A .nat → Interp level below A natSem
  | void {A} : Conv A .void → Interp level below A voidSem
  | id {A B x y} : Conv A (.id B x y) → Interp level below A (idSem x y)
  | sort {A j} (lower : j < level) : Conv A (.sort j) →
      Interp level below A ⟨fun T => ∃ S, below j lower T S, fun _ _ => True⟩
  | pi {A k B C SB F} : Conv A (.pi k B C) → Interp level below B SB →
      (∀ a, SB.good a → Interp level below (C.inst a) (F a)) →
      Interp level below A (piSem k SB F)
  | tree {A B C SB F} : Conv A (.wty B C) → Interp level below B SB →
      (∀ a, SB.good a → Interp level below (.app true C a) (F a)) →
      Interp level below A (treeSem SB F)

/-- the interpretation at a level. -/
def InterpAt (level : Nat) : Tm → Sem → Prop :=
  Interp level fun j _ => InterpAt j
termination_by level

/-- unfolds the interpretation at a level. -/
theorem interpAt_eq (level : Nat) : InterpAt level = Interp level fun j _ => InterpAt j := by
  rw [InterpAt]

/-- the universe of a level. -/
def univSem (j : Nat) : Sem := ⟨fun T => ∃ S, InterpAt j T S, fun _ _ => True⟩

/-- the interpretation only sees the conversion class of a type. -/
theorem Interp.conv {level below A S} (h : Interp level below A S) :
    ∀ {A'}, Conv A' A → Interp level below A' S := by
  intro A' same
  cases h with
  | bool c => exact .bool (same.trans c)
  | nat c => exact .nat (same.trans c)
  | void c => exact .void (same.trans c)
  | id c => exact .id (same.trans c)
  | sort l c => exact .sort l (same.trans c)
  | pi c d f => exact .pi (same.trans c) d f
  | tree c d f => exact .tree (same.trans c) d f

/-- conversion invariance at a level. -/
theorem InterpAt.conv {level A S} (h : InterpAt level A S) {A'} (same : Conv A' A) :
    InterpAt level A' S := by
  rw [interpAt_eq] at h ⊢; exact Interp.conv h same

/-- introduces the universe. -/
theorem InterpAt.univ {level j} (lower : j < level) : InterpAt level (.sort j) (univSem j) := by
  rw [interpAt_eq]; exact .sort lower (Conv.refl _)

/-- the interpretation is cumulative in the level. -/
theorem InterpAt.lift {level higher A S} (h : InterpAt level A S) (le : level ≤ higher) :
    InterpAt higher A S := by
  rw [interpAt_eq] at h ⊢
  induction h with
  | bool c => exact .bool c
  | nat c => exact .nat c
  | void c => exact .void c
  | id c => exact .id c
  | sort l c => exact .sort (Nat.lt_of_lt_of_le l le) c
  | pi c _ _ ihDom ihFam => exact .pi c ihDom ihFam
  | tree c _ _ ihDom ihFam => exact .tree c ihDom ihFam

/-- a semantic type closed under conversion of its terms. -/
structure Sem.Closed (S : Sem) : Prop where
  good : ∀ {a a'}, S.good a → Conv a' a → S.good a'
  real : ∀ {a a' v}, S.real a v → Conv a' a → S.real a' v

/-- every interpreted type is closed under conversion. -/
theorem InterpAt.closed {level A S} (h : InterpAt level A S) : S.Closed := by
  rw [interpAt_eq] at h
  induction h with
  | bool _ =>
      constructor
      · intro a a' g c; exact g.imp c.trans c.trans
      · intro a a' v r c
        exact r.imp (fun ⟨x, e⟩ => ⟨c.trans x, e⟩) (fun ⟨x, e⟩ => ⟨c.trans x, e⟩)
  | nat _ =>
      constructor
      · intro a a' g c
        cases g with
        | zero x => exact .zero (c.trans x)
        | succ x n => exact .succ (c.trans x) n
      · intro a a' v r c
        cases r with
        | zero x => exact .zero (c.trans x)
        | succ x n => exact .succ (c.trans x) n
  | void _ => exact ⟨fun g _ => g, fun r _ => r⟩
  | id _ => exact ⟨fun g c => ⟨g.1, c.trans g.2⟩, fun r _ => r⟩
  | sort _ _ =>
      exact ⟨fun ⟨S, i⟩ c => ⟨S, InterpAt.conv i c⟩, fun r _ => r⟩
  | @pi A k B C SB F _ _ _ _ ihFam =>
      constructor
      · intro f f' g c a ga
        exact (ihFam a ga).good (g a ga) (Conv.app c (Conv.refl a))
      · intro f f' v r c
        cases k with
        | true =>
            obtain ⟨env, body, e, test⟩ := r
            refine ⟨env, body, e, fun a w ga ra steps unfoldings value run => ?_⟩
            exact (ihFam a ga).real (test a w ga ra _ _ _ run) (Conv.app c (Conv.refl a))
        | false =>
            intro a ga
            exact (ihFam a ga).real (r a ga) (Conv.app c (Conv.refl a))
  | tree _ _ _ _ _ =>
      constructor
      · intro w w' g c
        cases g with
        | sup x a b => exact .sup (c.trans x) a b
      · intro w w' v r c
        cases r with
        | sup x a b d e => exact .sup (c.trans x) a b d e

/-- reads the parts of a rigid conversion of two parts. -/
theorem All₂.two {R a b c d} (h : All₂ R [a, b] [c, d]) : R a c ∧ R b d := by
  cases h with
  | cons x r => cases r with
    | cons y _ => exact ⟨x, y⟩

/-- convertible types have one interpretation, at whatever level. -/
theorem InterpAt.unique {i A S} (h : InterpAt i A S) :
    ∀ {j A' S'}, InterpAt j A' S' → Conv A A' → S = S' := by
  rw [interpAt_eq] at h
  induction h with
  | bool c =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' <;> rename_i c' <;>
        first
          | rfl
          | (have k := (c.symm.trans (same.trans (by assumption))).head rfl rfl
             exact absurd k.1 (by decide))
  | nat c =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' <;> rename_i c' <;>
        first
          | rfl
          | (have k := (c.symm.trans (same.trans (by assumption))).head rfl rfl
             exact absurd k.1 (by decide))
  | void c =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' <;> rename_i c' <;>
        first
          | rfl
          | (have k := (c.symm.trans (same.trans (by assumption))).head rfl rfl
             exact absurd k.1 (by decide))
  | @id A B x y c =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' with
      | id c' =>
          have k := (c.symm.trans (same.trans c')).head rfl rfl
          obtain ⟨_, _, parts⟩ := k
          cases parts with
          | cons _ r => cases r with
            | cons xs r => cases r with
              | cons ys _ =>
                  simp only [idSem, Sem.mk.injEq, and_true]
                  funext q
                  apply propext
                  exact ⟨fun ⟨e, p⟩ => ⟨xs.symm.trans (e.trans ys),
                      p.trans (Conv.map (f := Tm.refl) Par.refl xs)⟩,
                    fun ⟨e, p⟩ => ⟨xs.trans (e.trans ys.symm),
                      p.trans (Conv.map (f := Tm.refl) Par.refl xs.symm)⟩⟩
      | bool c' | nat c' | void c' | sort _ c' | pi c' _ _ | tree c' _ _ =>
          have k := (c.symm.trans (same.trans c')).head rfl rfl
          exact absurd k.1 (by decide)
  | @sort A l lower c =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' with
      | sort _ c' =>
          have k := (c.symm.trans (same.trans c')).head rfl rfl
          obtain ⟨_, level, _⟩ := k
          subst level
          rfl
      | bool c' | nat c' | void c' | id c' | pi c' _ _ | tree c' _ _ =>
          have k := (c.symm.trans (same.trans c')).head rfl rfl
          exact absurd k.1 (by simp)
  | @pi A k B C SB F c _ _ ihDom ihFam =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' with
      | @pi _ k' B' C' SB' F' c' dom' fam' =>
          have m := (c.symm.trans (same.trans c')).head rfl rfl
          obtain ⟨_, mark, parts⟩ := m
          have kk : k = k' := by cases k <;> cases k' <;> first | rfl | simp at mark
          subst kk
          obtain ⟨domains, codomains⟩ := parts.two
          have dom := ihDom (j := j) (by rw [interpAt_eq]; exact dom') domains
          subst dom
          have fam : ∀ a, SB.good a → F a = F' a := fun a ga =>
            ihFam a ga (j := j) (by rw [interpAt_eq]; exact fam' a ga) (codomains.subst _)
          simp only [piSem, Sem.mk.injEq]
          constructor
          · funext f
            exact propext ⟨fun g a ga => fam a ga ▸ g a ga, fun g a ga => fam a ga ▸ g a ga⟩
          · funext f v
            cases k with
            | true =>
                refine propext ⟨fun ⟨env, body, e, t⟩ => ⟨env, body, e, fun a w ga ra => ?_⟩,
                  fun ⟨env, body, e, t⟩ => ⟨env, body, e, fun a w ga ra => ?_⟩⟩
                · exact fam a ga ▸ t a w ga ra
                · exact (fam a ga).symm ▸ t a w ga ra
            | false =>
                exact propext ⟨fun g a ga => fam a ga ▸ g a ga,
                  fun g a ga => (fam a ga).symm ▸ g a ga⟩
      | bool c' | nat c' | void c' | id c' | sort _ c' | tree c' _ _ =>
          have m := (c.symm.trans (same.trans c')).head rfl rfl
          exact absurd m.1 (by decide)
  | @tree A B C SB F c _ _ ihDom ihFam =>
      intro j A' S' h' same
      rw [interpAt_eq] at h'
      cases h' with
      | @tree _ B' C' SB' F' c' dom' fam' =>
          have m := (c.symm.trans (same.trans c')).head rfl rfl
          obtain ⟨_, _, parts⟩ := m
          obtain ⟨domains, families⟩ := parts.two
          have dom := ihDom (j := j) (by rw [interpAt_eq]; exact dom') domains
          subst dom
          have fam : ∀ a, SB.good a → F a = F' a := fun a ga =>
            ihFam a ga (j := j) (by rw [interpAt_eq]; exact fam' a ga)
              (Conv.app families (Conv.refl a))
          have good : TreeGood SB F = TreeGood SB F' := by
            funext w
            apply propext
            constructor
            · intro g
              induction g with
              | sup x a _ ih => exact .sup x a fun b gb => ih b ((fam _ a).symm ▸ gb)
            · intro g
              induction g with
              | sup x a _ ih => exact .sup x a fun b gb => ih b (fam _ a ▸ gb)
          have real : TreeReal SB F = TreeReal SB F' := by
            funext w v
            apply propext
            constructor
            · intro r
              induction r with
              | sup x a va g _ ih =>
                  refine .sup x a va (fun b gb => good ▸ g b ((fam _ a).symm ▸ gb))
                    fun b wb gb rb s u v run => ?_
                  exact ih b wb ((fam _ a).symm ▸ gb) ((fam _ a).symm ▸ rb) _ _ _ run
            · intro r
              induction r with
              | sup x a va g _ ih =>
                  refine .sup x a va (fun b gb => good.symm ▸ g b (fam _ a ▸ gb))
                    fun b wb gb rb s u v run => ?_
                  exact ih b wb (fam _ a ▸ gb) (fam _ a ▸ rb) _ _ _ run
          simp only [treeSem, good, real]
      | bool c' | nat c' | void c' | id c' | sort _ c' | pi c' _ _ =>
          have m := (c.symm.trans (same.trans c')).head rfl rfl
          exact absurd m.1 (by decide)

end LambdaP.Pure
