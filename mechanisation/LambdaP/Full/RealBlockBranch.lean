/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealRenaming

/-!
# evaluating a structural clause
-/

namespace LambdaP.Full

/-- the names of the mutually recursive members. -/
def Block.names (B : Block) (j : Nat) : Name := totalName (B.first + j)

/-- the layout just before the major premise. -/
def Block.outer (B : Block) : Layout :=
  B.fixed.foldl (fun ρ d => Layout.push ρ d.1) (fun _ _ => none)

/-- the number of fixed runtime arguments. -/
def Block.arity (B : Block) := (B.fixed.filter Prod.fst).length

/-- the code of the case after all arguments have been supplied. -/
def Block.dispatch (B : Block) (j : Nat) (bs : List Expr) : Expr :=
  .case (.var 0) (caseTable B.family j bs)

/-- each member has its compiled runtime body. -/
def Block.Loaded (B : Block) (U : Signature) (R : Runtime) (F : Family) : Prop :=
  ∀ j M, F.members[j]? = some M → R.globals (B.names j) = B.runtime U F j M ∧
    (B.runtime U F j M).isSome = true

variable {P : Program} {U S : Signature} {R : Runtime} {Γ : Ctx} {B : Block}
  {F : Family} {j c f : Nat} {M : Member} {C : Ctor} {σ : Sub} {fixed : List Val}

/-- successful translation of a list includes each position. -/
theorem mapM_slot {α : Type} {g : α → Option Expr} {as : List α} {bs : List Expr} {a}
    (h : as.mapM g = some bs) (get : as[c]? = some a) :
    ∃ b, bs[c]? = some b ∧ g a = some b := by
  induction as generalizing bs c with
  | nil => cases get
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, gy, rest⟩ := bindCode h
    obtain ⟨ys, tail, eq⟩ := bindCode rest
    cases eq
    cases c with
    | zero => cases get; exact ⟨y, rfl, gy⟩
    | succ c => exact ih (bs := ys) (c := c) tail get

/-- invert the compiled table at any member. -/
theorem Block.Loaded.table (loaded : B.Loaded U R F) (mem : F.members[j]? = some M) :
    ∃ bs, R.globals (B.names j) = some (abstractions (B.arity+1) (B.dispatch j bs)) ∧
      ∀ {c C}, M.ctors[c]? = some C → ∃ e, bs[c]? = some e ∧ B.branch U F j c C = some e := by
  obtain ⟨g, someBody⟩ := loaded j M mem
  obtain ⟨e, eq⟩ := Option.isSome_iff_exists.mp someBody
  rw [eq] at g
  unfold Block.runtime at eq
  obtain ⟨bs, code, eq⟩ := bindCode eq
  cases eq
  refine ⟨bs, g, ?_⟩
  intro c C ctor
  have get : M.ctors.zipIdx[c]? = some (C, c) := by rw [List.getElem?_zipIdx, ctor]; simp
  obtain ⟨e, g, eq⟩ := mapM_slot code get
  exact ⟨e, g, eq⟩

/-- select a method from its typing derivation before closing the context. -/
theorem Judg.methodSlot {hs t b} (d : Judg U Γ (.fields hs (methodTele f F) b))
    (mem : F.members[j]? = some M) (ctor : M.ctors[c]? = some C)
    (get : hs.get (F.methodIndex j c) = some t) :
    Judg U Γ (.typed t ((methodType f F j c C).subst b)) := by
  suffices ∀ {cs : List (Nat × Nat × Ctor)} {i s},
      Judg U Γ (.fields s (cs.map fun (m, k, D) => ⟨true, methodType f F m k D, false⟩) b) →
      cs[i]? = some (j,c,C) → s.get i = some t →
      Judg U Γ (.typed t ((methodType f F j c C).subst b)) from
    this d (Family.methodAt mem ctor) get
  intro cs
  induction cs with
  | nil => intro _ _ _ g; cases g
  | cons head rest ih =>
    obtain ⟨m, k, D⟩ := head
    intro i s ty slot g
    cases ty with
    | cons x xs =>
      cases i with
      | zero => cases slot; cases g; exact x
      | succ i => exact ih xs slot g

/-- moving a layout past a known extension preserves supplies. -/
theorem Supplies.later {ρ env n tail} (h : Supplies S R Γ σ ρ env) (ext : Extra env n tail) :
    Supplies S R Γ σ (fun i d => ρ i (d + n)) tail := by
  intro i T slot k u e fresh code
  change ρ i (k + n) = some e at code
  rw [Nat.add_comm k n] at code
  exact h slot (ext.append fresh) code

/-- the layout of the fixed variables seen below `n` further binders, none of which is retained. -/
def Block.outerBy (B : Block) (n : Nat) : Layout :=
  fun i d => if i < n then none else B.outer (i - n) d

/-- one more binder which is not retained. -/
theorem Block.outerBy_succ (B : Block) (n : Nat) :
    (B.outerBy n).push false = B.outerBy (n + 1) := by
  funext i d
  cases i with
  | zero => simp [Layout.push, Block.outerBy]
  | succ i =>
    simp only [Layout.push, Block.outerBy]
    by_cases h : i < n
    · simp [h]
    · have h' : ¬ i + 1 < n + 1 := by omega
      simp [h, h', show i + 1 - (n + 1) = i - n by omega]

/-- realisation of the compiled branches at one closing substitution. the methods are checked
under the major binder and the `n` erased binders of the indices, which shift them by `n + 1`. -/
theorem Block.Loaded.branches (loaded : B.Loaded U R F)
    (world : RealWorld P R) (runs : P.Runs R) (ext : Extends U P.sig)
    (globals : Globals U P.sig R) (n : Nat)
    (len : fixed.length = B.arity)
    (sub : SubTyped P.sig σ Γ [])
    (supply : Supplies P.sig R Γ σ (B.outerBy (n + 1)) (pushAll .nil fixed))
    (shape : (B.motives.rename (· + (n + 1))).IsSpine)
    (pshape : (B.params.rename (· + (n + 1))).IsSpine)
    (d : Judg U Γ (.fields (B.methods.rename (· + (n + 1))) (methodTele B.family F)
      ((B.motives.rename (· + (n + 1))).spineSub
        ((B.params.rename (· + (n + 1))).spineSub blank)))) :
    Branches P.sig R B.family F ((B.params.rename (· + (n + 1))).subst σ)
      ((B.motives.rename (· + (n + 1))).subst σ) ((B.methods.rename (· + (n + 1))).subst σ)
      B.names fixed := by
  intro j M c C a xs t env v mem ctor size get feed call
  obtain ⟨bs, head, slots⟩ := loaded.table mem
  obtain ⟨e, sel, code⟩ := slots ctor
  have app := call.global head
  rw [← len] at app
  have run := app.branch sel
  obtain ⟨m, g, code⟩ := bindCode code
  obtain ⟨b, strip, er⟩ := bindCode code
  rw [slot_marks C.args B.names B.arity] at strip
  let ρ : Layout := fun i k => B.outer i (k + retained C.args + 1)
  let τ : Layout := fun i k => B.outerBy (n + 1) i (k + (1 + xs.length))
  have along : ρ.Along τ (· + (n + 1)) := by
    intro i k
    change (if i + (n + 1) < n + 1 then none else
      B.outer (i + (n + 1) - (n + 1)) (k + (1 + xs.length))) = B.outer i (k + retained C.args + 1)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, size, show k + (1 + retained C.args) =
      k + retained C.args + 1 by omega]
  obtain ⟨b', strip', er'⟩ := along.strip (S := U) (e := e) strip er
  have g' : (B.methods.rename (· + (n + 1))).get (F.methodIndex j c) =
      some (m.rename (· + (n + 1))) := by
    rw [rename_eq_subst, rename_eq_subst m]
    exact get_subst _ _ _ _ g
  have ty := d.methodSlot mem ctor g'
  rw [get_subst σ _ _ _ g'] at get
  cases get
  have extra : Extra (pushAll .nil fixed) (1 + xs.length)
      (branchEnv fixed (tag B.family j c) (pack xs)) :=
    (Extra.cons _ .nil).append (pack_extra _ xs)
  have base : (fun k => (((B.params.rename (· + (n + 1))).spineSub blank) k).subst σ) =
      ((B.params.rename (· + (n + 1))).subst σ).spineSub blank :=
    spineSub_subst' σ _ pshape blank
  have same : (((methodType B.family F j c C).subst
        ((B.motives.rename (· + (n + 1))).spineSub
          ((B.params.rename (· + (n + 1))).spineSub blank))).subst σ) =
      (methodType B.family F j c C).subst
        (((B.motives.rename (· + (n + 1))).subst σ).spineSub
          (((B.params.rename (· + (n + 1))).subst σ).spineSub blank)) := by
    rw [Tm.subst_subst, spineSub_subst' σ _ shape, base]
  rw [← same, len] at feed
  exact feed.strip world runs ext globals ty sub (supply.later extra) .refl
    (.reflexive ((ty.extend ext).subst sub)) strip' er' run

end LambdaP.Full
