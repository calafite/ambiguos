/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealStrip

/-!
# renaming the method under the major premise
-/

namespace LambdaP.Full

/-- each original variable has the same code at its renamed position. -/
def Layout.Along (ρ τ : Layout) (r : Ren) : Prop := ∀ i n, τ (r i) n = ρ i n

variable {ρ τ : Layout} {r : Ren} {S : Signature} {e : Expr}

/-- the same mark on both sides preserves the layout correspondence. -/
theorem Layout.Along.push (h : ρ.Along τ r) (k : Bool) :
    (ρ.push k).Along (τ.push k) r.up := by
  intro i n
  cases i with
  | zero => rfl
  | succ i => exact h i _

/-- giving the binder the same delayed argument preserves correspondence. -/
theorem Layout.Along.put (h : ρ.Along τ r) (slot : Slot) :
    (ρ.put slot).Along (τ.put slot) r.up := by
  intro i n
  cases i with
  | zero => rfl
  | succ i => exact h i n

/-- erasure commutes with every renaming respected by the two layouts. -/
theorem Layout.Along.erase (h : ρ.Along τ r) (S : Signature) (t : Tm) (mode : Output) :
    eraseWith S totalName τ mode (t.rename r) = eraseWith S totalName ρ mode t := by
  induction t generalizing r ρ τ mode <;> try rfl
  case var i => exact h i 0
  case lam k _ _ _ ih =>
    cases k <;> simp only [Tm.rename, eraseWith, ih (h.push _)]
  case app k _ _ fn arg =>
    cases k <;> simp only [Tm.rename, eraseWith, fn h, arg h]
  case letE k _ _ _ _ arg body =>
    cases k <;> simp only [Tm.rename, eraseWith, arg h, body (h.push _)]
  case jElim _ _ _ _ _ _ _ _ _ base _ _ => simp only [Tm.rename, eraseWith, base h]
  case litCase _ _ _ _ _ bs d s => simp only [Tm.rename, eraseWith, bs h, d h, s h]
  case prim _ _ args => simp only [Tm.rename, eraseWith, args h]
  case con _ _ _ _ _ _ args => simp only [Tm.rename, eraseWith, args h]
  case elim _ _ _ _ _ _ _ _ _ hs _ s => simp only [Tm.rename, eraseWith, hs h, s h]
  case cons _ _ hd tl =>
    cases mode with
    | fields ks =>
      cases ks with
      | nil => rfl
      | cons k ks => cases k <;> simp only [Tm.rename, eraseWith, hd h, tl h]
    | _ => simp only [Tm.rename, eraseWith, hd h, tl h]
  case branch _ _ _ b rest =>
    cases mode <;> simp only [Tm.rename, eraseWith, b h, rest h]

/-- a translated method body can be checked under the additional kernel binder. -/
theorem Layout.Along.strip {slots : List Slot} {m b : Tm} (h : ρ.Along τ r)
    (strip : methodBody (slots.map fun _ => true) m = some b)
    (er : eraseWith S totalName (ρ.assign slots) .term b = some e) :
    ∃ b', methodBody (slots.map fun _ => true) (m.rename r) = some b' ∧
      eraseWith S totalName (τ.assign slots) .term b' = some e := by
  induction slots generalizing r ρ τ m with
  | nil =>
    cases strip
    exact ⟨_, rfl, (h.erase S _ .term).trans er⟩
  | cons slot slots ih =>
    obtain ⟨D, body, rfl, next⟩ := methodBody_step strip
    rw [Layout.assign_cons] at er ⊢
    obtain ⟨x, eq, code⟩ := ih (h.put slot) next er
    exact ⟨x, eq, code⟩

/-- all the slots used by a plain method are retained. -/
theorem plain_marks {args : List Arg} (all : ∀ a ∈ args, a.Plain)
    (names : Nat → Name) (fixed : Nat) :
    args.map Arg.kept ++ (recursives [] 0 args).map (fun r => r.2.2.1) =
      (fieldSlots args ++ calls names fixed args).map (fun _ => true) := by
  have keys : args.map Arg.kept = args.map fun _ => true :=
    List.map_congr_left (fun a g => (all a g).kept)
  have recs : ∀ start flags,
      (recursives flags start args).map (fun r => r.2.2.1) =
      (recursives flags start args).map (fun _ => true) := by
    clear keys
    induction args with
    | nil => intro _ _; rfl
    | cons a args ih =>
      intro start flags
      have tail := ih (fun x g => all x (List.mem_cons_of_mem _ g)) (start+1) (a.isOrdinary :: flags)
      have plain := all _ (List.mem_cons_self ..)
      cases a with
      | ordinary => exact tail
      | recursive =>
        obtain ⟨rfl, _, _⟩ := plain
        exact congrArg (List.cons true) tail
  rw [keys, recs, List.map_append]
  simp [fieldSlots, calls, Function.comp_def]
  apply List.ext_getElem <;> simp

end LambdaP.Full
