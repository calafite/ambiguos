/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Raw.Confluence
import LambdaP.Full.Scope

/-!
# a typed equality is a raw conversion

every rule of the typed conversion relates two terms with a common raw reduct. the congruence rules
are the congruences of reduction and transitivity is confluence. so the heads of convertible types
are the same, which needs no typing at all.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S : Signature}

/-! ## congruences -/

/-- conversion under one former with two arguments. -/
theorem Conv.two {f : Tm → Tm → Tm}
    (step : ∀ {a a' b b'}, Par S a a' → Par S b b' → Par S (f a b) (f a' b')) {a a' b b' : Tm}
    (ha : Conv S a a') (hb : Conv S b b') : Conv S (f a b) (f a' b') :=
  (ha.map (f := fun x => f x b) fun h => step h (.rfl' _)).trans
    (hb.map (f := fun x => f a' x) fun h => step (.rfl' _) h)

/-- conversion under one former with three arguments. -/
theorem Conv.three {f : Tm → Tm → Tm → Tm}
    (step : ∀ {a a' b b' c c'}, Par S a a' → Par S b b' → Par S c c' →
      Par S (f a b c) (f a' b' c')) {a a' b b' c c' : Tm}
    (ha : Conv S a a') (hb : Conv S b b') (hc : Conv S c c') : Conv S (f a b c) (f a' b' c') :=
  (Conv.two (f := fun x y => f x y c) (fun h k => step h k (.rfl' _)) ha hb).trans
    (hc.map (f := fun x => f a' b' x) fun h => step (.rfl' _) (.rfl' _) h)

/-- one table with the branches of another, in its own order. -/
def Tm.recolour : Tm → Tm → Tm
  | .branch v b rest, other => .branch v ((other.find v).getD b) (rest.recolour other)
  | t, _ => t

/-- the lookups of the recoloured table. -/
theorem Tm.recolour_find (other : Tm) {bs : Tm} (table : bs.IsBranches) :
    (bs.recolour other).IsBranches ∧
      ∀ v, (bs.recolour other).find v = (bs.find v).map fun b => (other.find v).getD b := by
  induction bs with
  | nil => exact ⟨trivial, fun _ => rfl⟩
  | branch w b rest _ ih =>
    obtain ⟨shape, look⟩ := ih table.2
    refine ⟨⟨by rw [look, table.1]; rfl, shape⟩, fun v => ?_⟩
    simp only [Tm.recolour, Tm.find]
    split
    · next h => subst h; rfl
    · exact look v
  | _ => exact table.elim

/-- a table converts to its recolouring when the branches convert. -/
theorem Conv.recolour {other bs : Tm} (table : bs.IsBranches)
    (each : ∀ v b b', bs.find v = some b → other.find v = some b' → Conv S b b') :
    Conv S bs (bs.recolour other) := by
  induction bs with
  | nil => exact .refl _
  | branch w b rest _ ih =>
    refine .two (f := .branch w) .branch ?_ (ih table.2 fun v c c' e e' => each v c c' ?_ e')
    · cases h : other.find w with
      | none => exact .refl _
      | some b' => exact each w b b' (by simp [Tm.find]) h
    · have ne : w ≠ v := by rintro rfl; rw [table.1] at e; cases e
      simp only [Tm.find, ne, ite_false]
      exact e
  | _ => exact table.elim

/-- conversion of literal cases compares the tables by lookup. -/
theorem Conv.litCase {p p' bs bs' d d' s s' : Tm} (left : bs.IsBranches) (right : bs'.IsBranches)
    (same : ∀ v, (bs.find v).isSome = (bs'.find v).isSome)
    (each : ∀ v b b', bs.find v = some b → bs'.find v = some b' → Conv S b b')
    (hp : Conv S p p') (hd : Conv S d d') (hs : Conv S s s') :
    Conv S (.litCase p bs d s) (.litCase p' bs' d' s') := by
  have outer : Conv S (.litCase p bs d s) (.litCase p' bs d' s') :=
    .three (f := fun x y z => .litCase x bs y z) (fun a b c => .litCase a (.rfl' _) b c) hp hd hs
  have inner : Conv S (.litCase p' bs d' s') (.litCase p' (bs.recolour bs') d' s') :=
    (Conv.recolour left each).map (f := fun x => .litCase p' x d' s') fun h =>
      .litCase (.rfl' _) h (.rfl' _) (.rfl' _)
  obtain ⟨shape, look⟩ := Tm.recolour_find bs' left
  refine outer.trans (inner.trans (Par.conv (.table (.rfl' _) shape right (fun v => ?_)
    (fun v b b' e e' => ?_) (.rfl' _) (.rfl' _))))
  · rw [look, Option.isSome_map, same]
  · rw [look, Option.map_eq_some_iff] at e
    obtain ⟨c, _, rfl⟩ := e
    rw [e']
    exact .rfl' _

/-- what a judgement says about raw conversion. -/
def Form.Converts (S : Signature) : Form → Prop
  | .typed _ _ | .fields _ _ _ => True
  | .equal t u _ | .fieldsEqual t u _ _ => Conv S t u

/-- **every typed equality is a raw conversion.** -/
theorem Judg.converts {Γ : Ctx} {J : Form} (d : Judg S Γ J) : J.Converts S := by
  induction d <;> simp only [Form.Converts] at *
  case nilEq => exact .refl _
  case consEq ha hs => exact .two (f := .cons) .cons ha hs
  case reflexive => exact .refl _
  case symm h => exact h.symm
  case trans h k => exact h.trans k
  case convEq h _ => exact h
  case piCong ha hb => exact .two (f := .pi _) .pi ha hb
  case lamCong ha _ hb => exact .two (f := .lam _) .lam ha hb
  case appCong ha hb => exact .two (f := .app _) .app ha hb
  case letCong ht ha hb => exact .three (f := .letE _) .letE ht ha hb
  case abortCong ha hb => exact .two (f := .abort) .abort ha hb
  case idCong ha hx hy => exact .three (f := .id) .id ha hx hy
  case reflCong ha hb => exact .two (f := .refl) .refl ha hb
  case jCong A A' x x' P P' d d' y y' q q' _ _ _ _ _ _ _ _ ha hx hy hq hp hd =>
    exact (Conv.three (f := fun a b c => .jElim a b c d y q)
      (fun i j k => .jElim i j k (.rfl' _) (.rfl' _) (.rfl' _)) ha hx hp).trans
      (Conv.three (f := fun a b c => .jElim A' x' P' a b c)
        (fun i j k => .jElim (.rfl' _) (.rfl' _) (.rfl' _) i j k) hd hy hq)
  case primCong ha _ => exact ha.map (f := .prim _) .prim
  case dataCong hp hi _ => exact .two (f := .data _ _) .data hp hi
  case conCong hp ha _ => exact .two (f := .con _ _ _) .con hp ha
  case elimCong f F j M p p' ms ms' hs hs' ix ix' s s' _ _ _ _ _ _ _ _ _ _ hp hms hhs hi h =>
    exact (Conv.three (f := fun a b c => .elim f j a b c ix s)
      (fun i j k => .elim i j k (.rfl' _) (.rfl' _)) hp hms hhs).trans
      (Conv.two (f := fun a b => .elim f j p' ms' hs' a b)
        (fun i j => .elim (.rfl' _) (.rfl' _) (.rfl' _) i j) hi h)
  case splitCong f F j M p p' ms ms' hs hs' ix ix' s s' _ _ _ _ _ _ _ _ _ _ hp hms hhs hi h =>
    exact (Conv.three (f := fun a b c => .split f j a b c ix s)
      (fun i j k => .split i j k (.rfl' _) (.rfl' _)) hp hms hhs).trans
      (Conv.two (f := fun a b => .split f j p' ms' hs' a b)
        (fun i j => .split (.rfl' _) (.rfl' _) (.rfl' _) i j) hi h)
  case beta => exact Par.conv (.beta (.rfl' _) (.rfl' _))
  case zeta => exact Par.conv (.zeta (.rfl' _) (.rfl' _))
  case jRefl => exact Par.conv (.jRefl (.rfl' _))
  case splitElim =>
    exact Par.conv (.splitElim (.rfl' _) (.rfl' _) (.rfl' _) (.rfl' _) (.rfl' _))
  case callCong fits fits' _ h =>
    exact (Par.conv (.callApps fits (.rfl' _))).trans
      (h.trans (Par.conv (.callApps fits' (.rfl' _))).symm)
  case callApps fits _ _ => exact Par.conv (.callApps fits (.rfl' _))
  case litCaseBranch table _ found _ _ _ => exact Par.conv (.litBranch table found (.rfl' _))
  case litCaseFallback table _ found _ _ _ => exact Par.conv (.litFallback table found (.rfl' _))
  case primCompute found entry _ closed _ _ _ _ _ _ _ => exact Par.conv (.compute found entry closed)
  case unfold found _ closed _ _ _ _ => exact Par.conv (.unfold found closed)
  case iota family member ctor get ps as_ _ _ _ _ =>
    exact Par.conv (.iota family member ctor ps as_ get (.rfl' _) (.rfl' _) (.rfl' _) (.rfl' _) get)
  case litCaseCong bs _ _ _ _ _ _ left right _ same _ _ _ hp each fall hs =>
    obtain ⟨n, hn⟩ := Tm.fresh bs
    exact .litCase left right same each hp (fall n (hn n (Nat.le_refl _))) hs

/-- the two sides of a typed equality have a common raw reduct. -/
theorem Judg.conv_raw {Γ : Ctx} {t u A : Tm} (d : Judg S Γ (.equal t u A)) : Conv S t u :=
  d.converts

/-- the same for argument tuples. -/
theorem Judg.conv_fields {Γ : Ctx} {s t : Tm} {es : List Entry} {b : Sub}
    (d : Judg S Γ (.fieldsEqual s t es b)) : Conv S s t :=
  d.converts

end LambdaP.Full
