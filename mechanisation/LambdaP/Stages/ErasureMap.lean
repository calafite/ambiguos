/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Stages.Unrolling

/-!
# erasure and renaming of constants

a translation by auxiliary globals sends constants to constants. then the erasure of the translated
term is the erasure of the term with its runtime names changed. this is the identity
`|t†| = |t|†` of the paper. the same holds for the clauses of a structural block, and the recursor
globals are not changed.
-/

set_option autoImplicit false

namespace LambdaP

/-- changes every global name of an expression. -/
def Expr.mapNames (ν : Name → Name) : Expr → Expr
  | .var i => .var i
  | .glob g => .glob (ν g)
  | .lam b => .lam (b.mapNames ν)
  | .app f a => .app (f.mapNames ν) (a.mapNames ν)
  | .letE e b => .letE (e.mapNames ν) (b.mapNames ν)
  | .nil => .nil
  | .pair a b => .pair (a.mapNames ν) (b.mapNames ν)
  | .con t f => .con t (f.mapNames ν)
  | .case s t => .case (s.mapNames ν) (t.mapNames ν)
  | .alt t b r => .alt t (b.mapNames ν) (r.mapNames ν)
  | .dflt b => .dflt (b.mapNames ν)
  | .noalt => .noalt
  | .lit v => .lit v
  | .jay b => .jay (b.mapNames ν)
  | .unit => .unit
  | .prim o a => .prim o (a.mapNames ν)
  | .hprim o a => .hprim o (a.mapNames ν)
  | .trap => .trap

namespace Full

variable {S T : Signature} {names names' : Nat → Name} {ν : Name → Name} {κ : Closing}

/-- a layout with the names of its code changed. -/
def Layout.mapNames (ν : Name → Name) (ρ : Layout) : Layout :=
  fun i n => (ρ i n).map (Expr.mapNames ν)

/-- an output mode with the names of its code changed. -/
def Output.mapNames (ν : Name → Name) : Output → Output
  | .term => .term
  | .fields ks => .fields ks
  | .methods h => .methods (h.mapNames ν)
  | .branches d => .branches (d.mapNames ν)
  | .clauses cs => .clauses cs
  | .clause b bs => .clause b bs

/-- a layout under a binder. -/
theorem Layout.mapNames_push (ρ : Layout) (k : Bool) :
    (ρ.push k).mapNames ν = (ρ.mapNames ν).push k := by
  funext i n
  cases i with
  | zero => cases k <;> rfl
  | succ i => rfl

/-- a layout with a position for its newest variable. -/
theorem Layout.mapNames_place (ρ : Layout) (position : Option Nat) :
    (ρ.place position).mapNames ν = (ρ.mapNames ν).place position := by
  funext i n
  cases i with
  | zero => cases position <;> rfl
  | succ i => rfl

/-- a layout under new entries of the environment. -/
theorem Layout.mapNames_under (ρ : Layout) (count : Nat) :
    (ρ.under count).mapNames ν = (ρ.mapNames ν).under count := rfl

/-- the mode of the body of a clause has no names. -/
theorem Output.mapNames_body (bs : List Binder) : (Output.body bs).mapNames ν = .body bs := by
  cases bs <;> rfl

/-- a spine stops at anything other than a member, so erasure depends on the families only. -/
theorem eraseWith_families (fam : T.families = S.families) (ρ : Layout) (m : Output) (t : Tm) :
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

/-- **changing the runtime names changes the names of the code.** the recursor globals are kept. -/
theorem eraseWith_names (same : ∀ g, names' g = ν (names g))
    (recs : ∀ f j, ν (recName f j) = recName f j) (ρ : Layout) (m : Output) (t : Tm) :
    eraseWith S names' (ρ.mapNames ν) (m.mapNames ν) t =
      (eraseWith S names ρ m t).map (Expr.mapNames ν) := by
  induction t generalizing ρ m
  case var i => simp only [eraseWith, Layout.mapNames]
  case const g => simp only [eraseWith, same, Option.map_some, Expr.mapNames]
  case lam k _ body _ ih =>
    have clause : ∀ (b : Binder) (bs : List Binder),
        eraseWith S names' ((ρ.mapNames ν).place b.2) (.body bs) body =
          (eraseWith S names (ρ.place b.2) (.body bs) body).map (Expr.mapNames ν) := by
      intro b bs
      have h := ih (ρ.place b.2) (.body bs)
      rwa [Layout.mapNames_place, Output.mapNames_body] at h
    have hb := ih (ρ.push k) .term
    rw [Layout.mapNames_push] at hb
    simp only [Output.mapNames] at hb
    cases m
    case clause b bs => cases k <;> simp only [eraseWith, Output.mapNames, clause]
    all_goals
      cases k
      · simp only [eraseWith, Output.mapNames, hb]
      · simp only [eraseWith, Output.mapNames, hb]
        cases eraseWith S names (ρ.push true) .term _ <;> rfl
  case app k _ _ ihf iha =>
    have hf := ihf ρ .term
    have ha := iha ρ .term
    simp only [Output.mapNames] at hf ha
    cases k
    · simp only [eraseWith, hf]
    · simp only [eraseWith, hf, ha]
      cases eraseWith S names ρ .term _ <;> cases eraseWith S names ρ .term _ <;> rfl
  case letE k _ _ _ _ iha ihb =>
    have ha := iha ρ .term
    cases k
    · simp only [eraseWith]
      rw [← Layout.mapNames_push]
      exact ihb _ .term
    · have hb := ihb (ρ.push true) .term
      rw [Layout.mapNames_push] at hb
      simp only [Output.mapNames] at ha hb
      simp only [eraseWith, ha, hb]
      cases eraseWith S names ρ .term _ <;>
        cases eraseWith S names (ρ.push true) .term _ <;> rfl
  case jElim ihd _ _ =>
    have hd := ihd ρ .term
    simp only [Output.mapNames] at hd
    simp only [eraseWith, hd]
    cases eraseWith S names ρ .term _ <;> rfl
  case litCase _ ihb ihd ihs =>
    have hd := ihd ρ .term
    have hs := ihs ρ .term
    simp only [Output.mapNames] at hd hs
    simp only [eraseWith, hd, hs]
    cases eraseWith S names ρ .term _ with
    | none => rfl
    | some d =>
      have hb := ihb ρ (.branches d)
      simp only [Output.mapNames] at hb
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hb]
      cases eraseWith S names ρ .term _ <;> cases eraseWith S names ρ (.branches d) _ <;> rfl
  case prim ih =>
    have h := ih ρ .term
    simp only [Output.mapNames] at h
    simp only [eraseWith, h]
    cases eraseWith S names ρ .term _ <;> rfl
  case call _ ks _ ih =>
    have h := ih ρ (.fields ks)
    simp only [Output.mapNames] at h
    simp only [eraseWith, h]
    cases eraseWith S names ρ (.fields ks) _ <;> rfl
  case con f j c _ _ _ ih =>
    simp only [eraseWith]
    cases S.families f with
    | none => rfl
    | some F =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases F.members[j]? with
      | none => rfl
      | some M =>
        simp only [Option.bind_some]
        cases M.ctors[c]? with
        | none => rfl
        | some C =>
          have h := ih ρ (.fields (C.args.map Arg.kept))
          simp only [Output.mapNames] at h
          simp only [Option.bind_some, h]
          cases eraseWith S names ρ (.fields (C.args.map Arg.kept)) _ <;> rfl
  case elim f j _ _ _ _ _ _ _ ihh _ ihs =>
    have hh := ihh ρ (.methods (.glob (recName f j)))
    have hs := ihs ρ .term
    simp only [Output.mapNames, Expr.mapNames, recs] at hh hs
    simp only [eraseWith, hh, hs]
    cases eraseWith S names ρ (.methods (.glob (recName f j))) _ <;>
      cases eraseWith S names ρ .term _ <;> rfl
  case split f j _ _ _ _ _ _ _ ihh _ ihs =>
    simp only [eraseWith]
    cases S.families f with
    | none => rfl
    | some F =>
      have hh := ihh ρ (.clauses (F.clauses f j))
      have hs := ihs ρ .term
      simp only [Output.mapNames] at hh hs
      simp only [Option.bind_eq_bind, Option.bind_some, hh, hs]
      cases eraseWith S names ρ .term _ <;>
        cases eraseWith S names ρ (.clauses (F.clauses f j)) _ <;> rfl
  case nil => rcases m with _ | (_ | _) | _ | _ | (_ | _) | _ <;> rfl
  case cons iha iht =>
    have ha := iha ρ .term
    simp only [Output.mapNames] at ha
    rcases m with _ | (_ | ⟨k, ks⟩) | h | d | (_ | ⟨_ | ⟨t, n, bs⟩, cs⟩) | _
    · have ht := iht ρ .term
      simp only [Output.mapNames] at ht ⊢
      simp only [eraseWith, ha, ht]
      cases eraseWith S names ρ .term _ <;> cases eraseWith S names ρ .term _ <;> rfl
    · rfl
    · have ht := iht ρ (.fields ks)
      simp only [Output.mapNames] at ht ⊢
      cases k
      · simp only [eraseWith, ht]
      · simp only [eraseWith, ha, ht]
        cases eraseWith S names ρ .term _ <;> cases eraseWith S names ρ (.fields ks) _ <;> rfl
    · simp only [Output.mapNames, eraseWith, ha]
      cases eraseWith S names ρ .term _ with
      | none => rfl
      | some x =>
        have ht := iht ρ (.methods (.app h x))
        simp only [Output.mapNames, Expr.mapNames] at ht
        simpa only [Option.map_some, Option.bind_eq_bind, Option.bind_some] using ht
    · rfl
    · rfl
    · exact iht ρ (.clauses cs)
    · have hc := iha (ρ.under n) (.body bs)
      have ht := iht ρ (.clauses cs)
      rw [Layout.mapNames_under, Output.mapNames_body] at hc
      simp only [Output.mapNames] at ht ⊢
      simp only [eraseWith, hc, ht]
      split
      · cases eraseWith S names (ρ.under n) (.body bs) _ <;>
          cases eraseWith S names ρ (.clauses cs) _ <;> rfl
      · rfl
    · rfl
  case branch iha iht =>
    have ha := iha ρ .term
    simp only [Output.mapNames] at ha
    rcases m with _ | (_ | _) | _ | d | _ | _
    all_goals try rfl
    have ht := iht ρ (.branches d)
    simp only [Output.mapNames] at ht ⊢
    simp only [eraseWith, ha, ht]
    cases eraseWith S names ρ .term _ <;> cases eraseWith S names ρ (.branches d) _ <;> rfl
  all_goals simp only [eraseWith, Option.map_some, Expr.mapNames]

/-- a closing which sends constants to constants, and run facts to reflexivity or to themselves. -/
structure Closing.Renames (κ : Closing) (f : Nat → Nat) : Prop where
  name : ∀ g, κ.name g = .const (f g)
  fact : ∀ i, (∃ a x, κ.fact i = .refl a x) ∨ κ.fact i = .byRun i

/-- the closing which changes nothing. -/
def Closing.identity : Closing := ⟨.const, .byRun⟩

/-- the identity closing renames nothing. -/
theorem Closing.identity_renames : Closing.identity.Renames id := ⟨fun _ => rfl, fun _ => .inr rfl⟩

/-- the identity closing changes no term. -/
theorem Tm.close_identity (t : Tm) : t.close .identity = t := by
  induction t <;> simp only [Tm.close, *] <;> rfl

/-- the clause under the binders of a method, after a renaming of constants. -/
theorem methodBody_renames {f : Nat → Nat} (h : κ.Renames f) (marks : List Bool) (t : Tm) :
    methodBody marks (t.close κ) = (methodBody marks t).map (Tm.close κ) := by
  induction marks generalizing t with
  | nil => simp only [methodBody, Option.map_some]
  | cons k ks ih =>
    cases t
    case lam k' a b =>
      simp only [Tm.close, methodBody]
      split
      · exact ih b
      · rfl
    case const g => simp only [Tm.close, h.name, methodBody, Option.map_none]
    case byRun i =>
      rcases h.fact i with ⟨a, x, e⟩ | e <;>
        simp only [Tm.close, e, methodBody, Option.map_none]
    all_goals simp only [Tm.close, methodBody, Option.map_none]

/-- **erasure after a renaming of constants.** -/
theorem eraseWith_close {f : Nat → Nat} (h : κ.Renames f) (ρ : Layout) (m : Output) (t : Tm) :
    eraseWith S names ρ m (t.close κ) = eraseWith S (fun g => names (f g)) ρ m t := by
  induction t generalizing ρ m
  case const g => simp only [Tm.close, h.name, eraseWith]
  case byRun i =>
    rcases h.fact i with ⟨a, x, e⟩ | e <;> simp only [Tm.close, e, eraseWith]
  case lam k _ _ _ ih => cases k <;> cases m <;> simp only [Tm.close, eraseWith, ih]
  case app k _ _ ihf iha => cases k <;> simp only [Tm.close, eraseWith, ihf, iha]
  case letE k _ _ _ _ iha ihb => cases k <;> simp only [Tm.close, eraseWith, iha, ihb]
  case nil => cases m <;> simp only [Tm.close, eraseWith]
  case cons iha iht =>
    rcases m with _ | (_ | ⟨k, ks⟩) | _ | _ | (_ | ⟨_ | _, _⟩) | _
    all_goals first
      | (cases k <;> simp only [Tm.close, eraseWith, iha, iht])
      | simp only [Tm.close, eraseWith, methodBody_renames h, Option.isSome_map, iha, iht]
  case branch iha iht => cases m <;> simp only [Tm.close, eraseWith, iha, iht]
  all_goals simp only [Tm.close, eraseWith, *]

/-- a layout of variables has no names. -/
theorem Layout.openVars_mapNames : Layout.openVars.mapNames ν = Layout.openVars := rfl

/-- **the erasure identity** `|t†| = |t|†` for a translation which renames constants. -/
theorem erase_identity {f : Nat → Nat} (h : κ.Renames f) (fam : T.families = S.families)
    (same : ∀ g, names' (f g) = ν (names g)) (recs : ∀ f j, ν (recName f j) = recName f j)
    (t : Tm) :
    eraseWith T names' .openVars .term (t.close κ) =
      (eraseWith S names .openVars .term t).map (Expr.mapNames ν) := by
  rw [eraseWith_families fam, eraseWith_close h]
  have := eraseWith_names (S := S) (names := names) (names' := fun g => names' (f g)) (ν := ν)
    same recs .openVars .term t
  rwa [Layout.openVars_mapNames] at this

/-- the runtime names of a renaming of the total constants, which keeps the recursors. -/
def renameTotal (f : Nat → Nat) : Name → Name
  | .total i => if i % 2 = 0 then totalName (f (i / 2)) else .total i
  | n => n

/-- a renaming of the total constants acts on their runtime names. -/
theorem renameTotal_total (f : Nat → Nat) (g : Nat) :
    renameTotal f (totalName g) = totalName (f g) := by
  simp [renameTotal, totalName]

/-- a renaming of the total constants keeps the recursors. -/
theorem renameTotal_rec (f : Nat → Nat) (i j : Nat) :
    renameTotal f (recName i j) = recName i j := by
  simp only [renameTotal, recName]
  rw [ite_eq_right (by omega)]

/-- a layout which discards the newest variable has no names. -/
theorem Layout.dropped_mapNames :
    (Layout.openVars.push false).mapNames ν = Layout.openVars.push false := by
  funext i n; cases i <;> rfl

/-- a local absence check does not depend on the names of the constants. -/
theorem absence_close {f : Nat → Nat} (h : κ.Renames f) (fam : T.families = S.families) (b : Tm)
    (ok : (eraseWith S totalName (Layout.openVars.push false) .term b).isSome = true) :
    (eraseWith T totalName (Layout.openVars.push false) .term (b.close κ)).isSome = true := by
  rw [eraseWith_families fam, eraseWith_close h]
  have e := eraseWith_names (S := S) (names := totalName) (names' := fun g => totalName (f g))
    (ν := renameTotal f) (fun g => (renameTotal_total f g).symm) (renameTotal_rec f)
    (Layout.openVars.push false) .term b
  rw [Layout.dropped_mapNames] at e
  simp only [Output.mapNames] at e
  rw [e, Option.isSome_map]
  exact ok

/-- **a translation by renaming preserves erasability.** -/
theorem Erasable.close {f : Nat → Nat} (h : κ.Renames f) (facts : ∀ i, Erasable T (κ.fact i))
    (fam : T.families = S.families) {t : Tm} (ok : Erasable S t) : Erasable T (t.close κ) := by
  induction t <;> simp only [Erasable, Tm.close] at *
  case const g => rw [h.name]; trivial
  case byRun i => exact facts i
  case lam _ _ iha ihb =>
    exact ⟨iha ok.1, ihb ok.2.1, fun e => absence_close h fam _ (ok.2.2 e)⟩
  case letE _ _ _ iht iha ihb =>
    exact ⟨iht ok.1, iha ok.2.1, ihb ok.2.2.1, fun e => absence_close h fam _ (ok.2.2.2 e)⟩
  all_goals grind

/-- erasability depends on the families only. -/
theorem Erasable.families (fam : T.families = S.families) {t : Tm} (ok : Erasable S t) :
    Erasable T t := by
  induction t <;> simp only [Erasable] at *
  case lam _ _ iha ihb =>
    refine ⟨iha ok.1, ihb ok.2.1, fun e => ?_⟩
    rw [eraseWith_families fam]
    exact ok.2.2 e
  case letE _ _ _ iht iha ihb =>
    refine ⟨iht ok.1, iha ok.2.1, ihb ok.2.2.1, fun e => ?_⟩
    rw [eraseWith_families fam]
    exact ok.2.2.2 e
  all_goals grind

/-! ## structural blocks -/

/-- the method at a position after a renaming of constants. -/
theorem get_renames {f : Nat → Nat} (h : κ.Renames f) (s : Tm) (n : Nat) :
    (s.close κ).get n = (s.get n).map (Tm.close κ) := by
  induction s generalizing n
  case cons iha iht => cases n <;> simp only [Tm.close, Tm.get, Option.map_some, iht]
  case const g => simp only [Tm.close, h.name, Tm.get, Option.map_none]
  case byRun i =>
    rcases h.fact i with ⟨a, x, e⟩ | e <;> simp only [Tm.close, e, Tm.get, Option.map_none]
  all_goals simp only [Tm.close, Tm.get, Option.map_none]

/-- applying to variables keeps the names of the head. -/
theorem applyVars_mapNames (e : Expr) (offset n : Nat) :
    (applyVars e offset n).mapNames ν = applyVars (e.mapNames ν) offset n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp only [applyVars, ih, Expr.mapNames]

/-- abstractions keep the names of the body. -/
theorem abstractions_mapNames (n : Nat) (e : Expr) :
    (abstractions n e).mapNames ν = abstractions n (e.mapNames ν) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [abstractions, Expr.mapNames, ih]

/-- a generated call mentions one global name. -/
theorem childCall_mapNames {ns : Nat → Name} (keep : ∀ j, ν (ns j) = ns j)
    (fixed fields position j arity depth : Nat) :
    (childCall ns fixed fields position j arity depth).mapNames ν =
      childCall ns fixed fields position j arity depth := by
  simp only [childCall, abstractions_mapNames, Expr.mapNames, applyVars_mapNames, keep]

/-- the slots of a clause have only the names of the block. -/
theorem Block.layout_mapNames (B : Block) (args : List Arg)
    (keep : ∀ g, ν (totalName g) = totalName g) :
    (B.layout args).mapNames ν = B.layout args := by
  have fixed : ∀ (ds : List (Bool × Tm)) (ρ : Layout), ρ.mapNames ν = ρ →
      Layout.mapNames ν (ds.foldl (fun ρ d => Layout.push ρ d.1) ρ) =
        ds.foldl (fun ρ d => Layout.push ρ d.1) ρ := by
    intro ds
    induction ds with
    | nil => exact fun _ h => h
    | cons d ds ih =>
      intro ρ h
      exact ih _ (by rw [Layout.mapNames_push, h])
  have outer := fixed B.fixed (fun _ _ => none) rfl
  funext i depth
  simp only [Layout.mapNames, Block.layout]
  split
  · rename_i slot found
    have mem := List.mem_of_getElem? found
    simp only [List.mem_reverse, List.mem_append] at mem
    rcases mem with mem | mem
    · simp only [fieldSlots, List.mem_map] at mem
      obtain ⟨⟨a, i⟩, _, rfl⟩ := mem
      simp only
      split <;> rfl
    · simp only [calls, List.mem_map] at mem
      obtain ⟨⟨position, flags, k, tele, j, ix⟩, _, rfl⟩ := mem
      simp only
      split
      · simp only [Option.map_some, childCall_mapNames (fun j => keep _)]
      · rfl
  · exact congrFun (congrFun outer _) _

/-- a translated block has the layout of the block. -/
theorem Block.layout_close (B : Block) (args : List Arg) :
    (B.close κ).layout args = B.layout args := by
  have marks : ∀ (ds : List (Bool × Tm)) (ρ : Layout),
      (closeTele κ ds).foldl (fun ρ d => Layout.push ρ d.1) ρ =
        ds.foldl (fun ρ d => Layout.push ρ d.1) ρ := by
    intro ds
    induction ds with
    | nil => exact fun _ => rfl
    | cons d ds ih => exact fun ρ => ih _
  have count : ((closeTele κ B.fixed).filter Prod.fst).length =
      (B.fixed.filter Prod.fst).length := by
    induction B.fixed with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨k, a⟩ := d
      cases k <;> simp_all [closeTele]
  funext i depth
  simp only [Block.layout, Block.close, marks, count]

/-- a case table has the names of its branches. -/
theorem caseTable_mapNames (f j : Nat) (branches : List Expr) :
    (caseTable f j branches).mapNames ν = caseTable f j (branches.map (Expr.mapNames ν)) := by
  unfold caseTable
  suffices ∀ (bs : List Expr) (i : Nat),
      ((bs.zipIdx i).foldr (fun (b, c) rest => Expr.alt (tag f j c) b rest) .noalt).mapNames ν =
        ((bs.map (Expr.mapNames ν)).zipIdx i).foldr
          (fun (b, c) rest => Expr.alt (tag f j c) b rest) .noalt from this branches 0
  intro bs
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih => intro i; simp only [List.map_cons, List.zipIdx_cons, List.foldr_cons,
      Expr.mapNames, ih]

/-- a list of optional results under a map. -/
theorem mapM_map {α β γ : Type} (xs : List α) (f : α → Option β) (g : α → Option γ) (h : β → γ)
    (same : ∀ x ∈ xs, g x = (f x).map h) : xs.mapM g = (xs.mapM f).map (List.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    rw [same x (by simp), ih fun y m => same y (by simp [m])]
    cases f x with
    | none => rfl
    | some b => cases xs.mapM f <;> rfl

/-- **the erasure identity for the clauses of a structural block.** -/
theorem runtimeWith_close {f : Nat → Nat} (h : κ.Renames f) (fam : T.families = S.families)
    (same : ∀ g, names' (f g) = ν (names g)) (recs : ∀ f j, ν (recName f j) = recName f j)
    (keep : ∀ g, ν (totalName g) = totalName g) (B : Block) (F : Family) (j : Nat) (M : Member) :
    Stages.runtimeWith names' (B.close κ) T F j M =
      (Stages.runtimeWith names B S F j M).map (Expr.mapNames ν) := by
  have branch : ∀ c C, Stages.branchWith names' (B.close κ) T F j c C =
      (Stages.branchWith names B S F j c C).map (Expr.mapNames ν) := by
    intro c C
    simp only [Stages.branchWith]
    rw [show (B.close κ).methods = B.methods.close κ from rfl, get_renames h]
    cases B.methods.get (F.methodIndex j c) with
    | none => rfl
    | some method =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [methodBody_renames h]
      cases methodBody _ method with
      | none => rfl
      | some body =>
        simp only [Option.map_some, Option.bind_some]
        rw [eraseWith_families fam, eraseWith_close h, Block.layout_close]
        have e := eraseWith_names (S := S) (names := names) (names' := fun g => names' (f g))
          (ν := ν) same recs (B.layout C.args) .term body
        rwa [Block.layout_mapNames B _ keep] at e
  have count : ((B.close κ).fixed.filter Prod.fst).length = (B.fixed.filter Prod.fst).length := by
    show ((closeTele κ B.fixed).filter Prod.fst).length = _
    induction B.fixed with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨k, a⟩ := d
      cases k <;> simp_all [closeTele]
  simp only [Stages.runtimeWith]
  rw [mapM_map M.ctors.zipIdx (fun (C, c) => Stages.branchWith names B S F j c C)
    (fun (C, c) => Stages.branchWith names' (B.close κ) T F j c C) (Expr.mapNames ν)
    fun x _ => branch x.2 x.1]
  rw [count, show (B.close κ).family = B.family from rfl]
  cases M.ctors.zipIdx.mapM fun (C, c) => Stages.branchWith names B S F j c C with
  | none => rfl
  | some branches =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      abstractions_mapNames, Expr.mapNames, caseTable_mapNames]

/-- the recursor of a member has only recursor names. -/
theorem recBody_mapNames (recs : ∀ f j, ν (recName f j) = recName f j) (f : Nat) (F : Family)
    (j : Nat) (M : Member) : (recBody f F j M).mapNames ν = recBody f F j M := by
  have foldl : ∀ (es : List Expr) (e : Expr), (∀ x ∈ es, x.mapNames ν = x) →
      e.mapNames ν = e → (es.foldl Expr.app e).mapNames ν = es.foldl Expr.app e := by
    intro es
    induction es with
    | nil => exact fun _ _ h => h
    | cons x es ih =>
      intro e hx he
      refine ih _ (fun y m => hx y (by simp [m])) ?_
      simp only [Expr.mapNames, he, hx x (by simp)]
  have branch : ∀ c C, (recBranch f F j c C).mapNames ν = recBranch f F j c C := by
    intro c C
    unfold recBranch
    refine foldl _ _ (fun x m => ?_) rfl
    simp only [List.mem_append, List.mem_map, List.mem_filterMap] at m
    rcases m with ⟨i, _, rfl⟩ | ⟨g, hg, e⟩
    · rfl
    · simp only [calls, List.mem_map] at hg
      obtain ⟨⟨position, flags, k, tele, j', ix⟩, _, rfl⟩ := hg
      simp only at e
      split at e
      · cases e
        exact childCall_mapNames (fun j => recs f j) _ _ _ _ _ _
      · cases e
  simp only [recBody, abstractions_mapNames, Expr.mapNames, caseTable_mapNames, List.map_map]
  congr 3
  apply List.map_congr_left
  intro x _
  exact branch x.2 x.1

/-- a translated block under the identity closing. -/
theorem Block.close_identity (B : Block) : B.close .identity = B := by
  have tele : closeTele .identity B.fixed = B.fixed := by
    unfold closeTele
    conv => rhs; rw [← List.map_id B.fixed]
    exact List.map_congr_left fun d _ => by rw [Tm.close_identity]; rfl
  unfold Block.close
  rw [tele, Tm.close_identity, Tm.close_identity, Tm.close_identity]

/-- **the runtime code of a pure program mentions only total names.** -/
theorem Pure.bodies_mapNames {P : Program} (h : Pure P)
    (recs : ∀ f j, ν (recName f j) = recName f j) (keep : ∀ g, ν (totalName g) = totalName g)
    (g : Nat) : (P.bodies g).map (Expr.mapNames ν) = P.bodies g := by
  induction h with
  | empty => rfl
  | family _ _ _ ih | operation _ _ _ ih | higher _ _ _ _ _ _ ih => exact ih
  | @define P g' A body e _ _ _ _ code ih =>
    simp only [insertAt]
    split
    · have := erase_identity (S := P.sig) (T := P.sig) Closing.identity_renames rfl
        (names := totalName) (names' := totalName) (ν := ν) (fun g => (keep g).symm) recs body
      rw [Tm.close_identity] at this
      unfold erase at code
      rw [code] at this
      exact this.symm
    · exact ih
  | @block P B F types _ _ ih =>
    rw [← Program.addBlock_total]
    rcases P.addBlock_cases (B := B) (F := F) totalName types (g := g) with
      ⟨j, M, m, rfl⟩ | ⟨old, _⟩
    · rw [(P.addBlock_new totalName B types m).2]
      have := runtimeWith_close (S := P.sig) (T := P.sig) Closing.identity_renames rfl
        (names := totalName) (names' := totalName) (ν := ν) (fun g => (keep g).symm) recs keep
        B F j M
      rw [Block.close_identity] at this
      exact this.symm
    · rw [(P.addBlock_old totalName types old).2]
      exact ih

/-- the code under a number of abstractions, with its names changed. -/
theorem underLams_mapNames (n : Nat) (e : Expr) :
    underLams n (e.mapNames ν) = (underLams n e).map (Expr.mapNames ν) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => cases e <;> first | rfl | exact ih _

/-- **the body of a higher-order primitive of a pure program mentions only total names.** -/
theorem Pure.entry_mapNames {P : Program} (h : Pure P)
    (recs : ∀ f j, ν (recName f j) = recName f j) (keep : ∀ g, ν (totalName g) = totalName g)
    (g : Nat) : (P.entry g).mapNames ν = P.entry g := by
  have same := h.bodies_mapNames recs keep g
  unfold Program.entry
  cases P.sig.operations g with
  | none => rfl
  | some ks =>
    cases code : P.bodies g with
    | none => rfl
    | some e =>
      rw [code] at same
      simp only [Option.map_some, Option.some.injEq] at same
      have out := underLams_mapNames (ν := ν) (ks.count true) e
      rw [same] at out
      simp only [Option.bind_some]
      cases inner : underLams (ks.count true) e with
      | none => rfl
      | some b =>
        rw [inner] at out
        exact (Option.some.inj out).symm

end Full

end LambdaP
