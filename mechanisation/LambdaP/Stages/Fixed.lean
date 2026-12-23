/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Stages.Closing

/-!
# declarations which a translation leaves alone

the families and the primitives belong to the pure base, which a translation does not change. a
declaration is fixed when every term in it is fixed. then every type and every reduct computed from
it commutes with the translation.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {κ : Closing}

/-- the types and indices of an argument are fixed. -/
def Arg.Fixed (κ : Closing) : Arg → Prop
  | .ordinary _ t => LambdaP.Full.Fixed κ t
  | .recursive _ tele _ ix => (∀ d ∈ tele, LambdaP.Full.Fixed κ d.2) ∧ LambdaP.Full.Fixed κ ix

/-- every argument and the result indices of a constructor are fixed. -/
structure Ctor.Fixed (κ : Closing) (C : Ctor) : Prop where
  args : ∀ a ∈ C.args, a.Fixed κ
  result : LambdaP.Full.Fixed κ C.result

/-- every index type and every constructor of a member is fixed. -/
structure Member.Fixed (κ : Closing) (M : Member) : Prop where
  indices : ∀ t ∈ M.indices, LambdaP.Full.Fixed κ t
  ctors : ∀ C ∈ M.ctors, C.Fixed κ

/-- every term of a mutual family is fixed. -/
structure Family.Fixed (κ : Closing) (F : Family) : Prop where
  params : ∀ t ∈ F.params, LambdaP.Full.Fixed κ t
  members : ∀ M ∈ F.members, M.Fixed κ

/-- the types and the answers of a primitive are fixed. -/
structure Primitive.Fixed (κ : Closing) (p : Primitive) : Prop where
  args : ∀ t ∈ p.args, LambdaP.Full.Fixed κ t
  result : LambdaP.Full.Fixed κ p.result
  table : ∀ key out, p.table key = some out → LambdaP.Full.Fixed κ out

/-- a fixed term stays fixed under renaming. -/
theorem Fixed.rename (c : κ.Closed) {t : Tm} (h : Fixed κ t) (r : Ren) : Fixed κ (t.rename r) := by
  unfold Fixed
  rw [Tm.close_rename c, h]

/-- a list of fixed terms is not changed. -/
theorem Fixed.map {ts : List Tm} (h : ∀ t ∈ ts, Fixed κ t) : ts.map (Tm.close κ) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, h t (by simp), ih fun u m => h u (by simp [m])]

/-- a telescope of fixed types is not changed. -/
theorem Fixed.tele {tele : List (Bool × Tm)} (h : ∀ d ∈ tele, Fixed κ d.2) :
    closeTele κ tele = tele := by
  induction tele with
  | nil => rfl
  | cons d rest ih =>
    simp only [closeTele, List.map_cons] at *
    rw [show d.2.close κ = d.2 from h d (by simp), ih fun u m => h u (by simp [m])]

/-- a product of fixed types is fixed. -/
theorem Fixed.pis {tele : List (Bool × Tm)} {b : Tm} (h : ∀ d ∈ tele, Fixed κ d.2)
    (hb : Fixed κ b) : Fixed κ (pis tele b) := by
  unfold Fixed
  rw [pis_close, Fixed.tele h, hb]

/-- applying to a fixed argument list. -/
theorem apps_close_fixed {s : Tm} (h : Fixed κ s) (f : Tm) (ks : List Bool) :
    (apps f ks s).close κ = apps (f.close κ) ks s := by
  induction s generalizing f ks with
  | cons a t _ ih =>
    unfold Fixed at h
    simp only [Tm.close, Tm.cons.injEq] at h
    cases ks <;> simp only [apps] <;> rw [ih h.2] <;> simp only [Tm.close, h.1]
  | _ => cases ks <;> rfl

/-- a spine of fixed terms applied to a fixed head is fixed. -/
theorem Fixed.apps {f s : Tm} (hf : Fixed κ f) (hs : Fixed κ s) (ks : List Bool) :
    Fixed κ (apps f ks s) := by
  unfold Fixed
  rw [apps_close_fixed hs, hf]

/-- a list of closed entries of fixed types is not changed. -/
theorem bound_close {ts : List Tm} (h : ∀ t ∈ ts, Fixed κ t) :
    (bound ts).map (Entry.close κ) = bound ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [bound, List.map_cons, List.map_map] at *
    rw [show Entry.close κ ⟨true, t, true⟩ = ⟨true, t, true⟩ by
      simp only [Entry.close]; rw [show t.close κ = t from h t (by simp)]]
    rw [ih fun u m => h u (by simp [m])]

/-- the type of a fixed argument is fixed. -/
theorem Arg.Fixed.type {a : Arg} (h : a.Fixed κ) (f p o : Nat) :
    LambdaP.Full.Fixed κ (a.type f p o) := by
  cases a with
  | ordinary k t => exact h
  | recursive k tele j ix =>
    refine LambdaP.Full.Fixed.pis h.1 ?_
    show (Tm.data f j _ ix).close κ = _
    simp only [Tm.close, varSpine_close]
    rw [show ix.close κ = ix from h.2]

/-- the telescope of a fixed constructor is not changed. -/
theorem entries_close {f p : Nat} (o : Nat) {args : List Arg} (h : ∀ a ∈ args, a.Fixed κ) :
    (entries f p o args).map (Entry.close κ) = entries f p o args := by
  induction args generalizing o with
  | nil => rfl
  | cons a rest ih =>
    simp only [entries, List.map_cons, Entry.close]
    rw [show (a.type f p o).close κ = _ from (h a (by simp)).type f p o,
      ih _ fun u m => h u (by simp [m])]

/-- the type of a motive is fixed. -/
theorem motiveType_fixed {f j l : Nat} {F : Family} {M : Member} (h : M.Fixed κ) :
    Fixed κ (motiveType f F j M l) := by
  refine Fixed.pis ?_ ?_
  · intro d m
    simp only [List.mem_map] at m
    obtain ⟨t, mt, rfl⟩ := m
    exact h.indices t mt
  · simp only [Fixed, Tm.close, varSpine_close]

/-- the telescope of motives is not changed. -/
theorem motiveTele_close (c : κ.Closed) {f l : Nat} {F : Family} (m : Nat) {Ms : List Member}
    (h : ∀ M ∈ Ms, M.Fixed κ) :
    (motiveTele f F l m Ms).map (Entry.close κ) = motiveTele f F l m Ms := by
  induction Ms generalizing m with
  | nil => rfl
  | cons M rest ih =>
    simp only [motiveTele, List.map_cons, Entry.close]
    rw [(motiveType_fixed (h M (by simp))).rename c, ih _ fun u v => h u (by simp [v])]

/-- the field binders of a method are fixed. -/
theorem fieldBinders_fixed (c : κ.Closed) {f p ms : Nat} (flags : List Bool) (o : Nat)
    {args : List Arg} (h : ∀ a ∈ args, a.Fixed κ) :
    ∀ d ∈ fieldBinders f p ms flags o args, Fixed κ d.2 := by
  induction args generalizing flags o with
  | nil => intro d m; cases m
  | cons a rest ih =>
    intro d m
    simp only [fieldBinders, List.mem_cons] at m
    rcases m with rfl | m
    · exact ((h a (by simp)).type f p o).rename c _
    · exact ih _ _ (fun u v => h u (by simp [v])) d m

/-- the recorded recursive fields of a fixed constructor are fixed. -/
theorem recursives_fixed (flags : List Bool) (o : Nat) {args : List Arg}
    (h : ∀ a ∈ args, a.Fixed κ) :
    ∀ d ∈ recursives flags o args, (∀ e ∈ d.2.2.2.1, Fixed κ e.2) ∧ Fixed κ d.2.2.2.2.2 := by
  induction args generalizing flags o with
  | nil => intro d m; cases m
  | cons a rest ih =>
    intro d m
    have rest' := fun flags o => ih flags o fun u v => h u (by simp [v])
    cases a with
    | ordinary k t => exact rest' _ _ d m
    | recursive k tele j ix =>
      simp only [recursives, List.mem_cons] at m
      rcases m with rfl | m
      · exact h (.recursive k tele j ix) (by simp)
      · exact rest' _ _ d m

/-- a renamed telescope of fixed types is fixed. -/
theorem renameTele_fixed (c : κ.Closed) (r : Ren) (n : Nat) {tele : List (Bool × Tm)}
    (h : ∀ d ∈ tele, Fixed κ d.2) : ∀ d ∈ renameTele r n tele, Fixed κ d.2 := by
  induction tele generalizing n with
  | nil => intro d m; cases m
  | cons e rest ih =>
    intro d m
    obtain ⟨k, a⟩ := e
    simp only [renameTele, List.mem_cons] at m
    rcases m with rfl | m
    · exact Fixed.rename c (h (k, a) (by simp)) _
    · exact ih _ (fun u v => h u (by simp [v])) d m

/-- the hypothesis binders of a method are fixed. -/
theorem hypothesisBinders_fixed (c : κ.Closed) (ms fields done : Nat)
    {recs : List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm)}
    (h : ∀ d ∈ recs, (∀ e ∈ d.2.2.2.1, Fixed κ e.2) ∧ Fixed κ d.2.2.2.2.2) :
    ∀ d ∈ hypothesisBinders ms fields done recs, Fixed κ d.2 := by
  induction recs generalizing done with
  | nil => intro d m; cases m
  | cons e rest ih =>
    intro d m
    obtain ⟨position, flags, k, tele, j, ix⟩ := e
    simp only [hypothesisBinders, List.mem_cons] at m
    have here := h (position, flags, k, tele, j, ix) (by simp)
    rcases m with rfl | m
    · refine Fixed.pis (renameTele_fixed c _ _ here.1) ?_
      have one := Fixed.apps (κ := κ) (f := .var (tele.length + done + fields + (ms - 1 - j))) rfl
        (here.2.rename c (Ren.upN tele.length fun i =>
          skip flags ms i + (fields - position) + done)) []
      have two := Fixed.apps (κ := κ) (f := .var (tele.length + done + (fields - 1 - position))) rfl
        (varSpine_close tele.length 0) (tele.map Prod.fst)
      show Tm.app true _ _ = _
      rw [one, two]
    · exact ih _ (fun u v => h u (by simp [v])) d m

/-- the type of a method is fixed. -/
theorem methodType_fixed (c : κ.Closed) {f j k : Nat} {F : Family} {C : Ctor} (h : C.Fixed κ) :
    Fixed κ (methodType f F j k C) := by
  unfold methodType
  refine Fixed.pis (fieldBinders_fixed c _ _ h.args) (Fixed.pis
    (hypothesisBinders_fixed c _ _ _ (recursives_fixed _ _ h.args)) ?_)
  have one := Fixed.apps (κ := κ) (f := .var ((recursives [] 0 C.args).length + C.args.length +
    (F.members.length - 1 - j))) rfl (h.result.rename c fun i =>
      skip (C.args.map Arg.isOrdinary).reverse F.members.length i +
        (recursives [] 0 C.args).length) []
  show Tm.app true _ _ = _
  rw [one]
  simp only [Tm.close, varSpine_close]

/-- every listed constructor of a fixed family is fixed. -/
theorem Family.Fixed.constructors {F : Family} (h : F.Fixed κ) :
    ∀ d ∈ F.constructors, d.2.2.Fixed κ := by
  intro d m
  simp only [Family.constructors, List.mem_flatten, List.mem_map] at m
  obtain ⟨l, ⟨⟨M, j⟩, hM, rfl⟩, hd⟩ := m
  simp only [List.mem_map] at hd
  obtain ⟨⟨C, k⟩, hC, rfl⟩ := hd
  have hM' := List.fst_mem_of_mem_zipIdx hM
  have hC' := List.fst_mem_of_mem_zipIdx hC
  exact (h.members M hM').ctors C hC'

/-- the telescope of methods is not changed. -/
theorem methodTele_close (c : κ.Closed) {f : Nat} {F : Family} (h : F.Fixed κ) :
    (methodTele f F).map (Entry.close κ) = methodTele f F := by
  unfold methodTele
  rw [List.map_map]
  apply List.map_congr_left
  intro d m
  obtain ⟨j, k, C⟩ := d
  simp only [Function.comp, Entry.close]
  rw [methodType_fixed c (h.constructors _ m)]

/-- the indices of a constructed value. -/
theorem resultIndices_close (c : κ.Closed) {f : Nat} {F : Family} {C : Ctor} (h : C.Fixed κ)
    {p a : Tm} (ps : p.IsSpine) (as_ : a.IsSpine) :
    (resultIndices f F C p a).close κ = resultIndices f F C (p.close κ) (a.close κ) := by
  unfold resultIndices
  rw [Tm.close_subst c, fieldSub_close _ _ as_, spineSub_close _ ps, blank_close,
    show C.result.close κ = _ from h.result]

/-- translating the instance of a fixed telescope. -/
theorem closeTele_subst (c : κ.Closed) (σ : Sub) (n : Nat) {tele : List (Bool × Tm)}
    (h : ∀ d ∈ tele, Fixed κ d.2) :
    closeTele κ (substTele σ n tele) = substTele (σ.close κ) n tele := by
  induction tele generalizing n with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨k, a⟩ := d
    simp only [substTele, closeTele, List.map_cons] at *
    rw [Tm.close_subst c, Sub.close_upN c, show a.close κ = a from h (k, a) (by simp),
      ih _ fun u v => h u (by simp [v])]

/-- the field at a position of a translated tuple. -/
theorem getD_close {a : Tm} (h : a.IsSpine) (n : Nat) :
    ((a.get n).getD .nil).close κ = ((a.close κ).get n).getD .nil := by
  rw [get_close_spine _ h]
  cases a.get n <;> rfl

/-- the recursion hypotheses of a computation step. -/
theorem hypotheses_close (c : κ.Closed) {f : Nat} {p ms hs a : Tm} (as_ : a.IsSpine) (b : Sub)
    {recs : List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm)}
    (h : ∀ d ∈ recs, (∀ e ∈ d.2.2.2.1, Fixed κ e.2) ∧ Fixed κ d.2.2.2.2.2) (es : List Entry) :
    (hypotheses f p ms hs b a recs es).close κ =
      hypotheses f (p.close κ) (ms.close κ) (hs.close κ) (b.close κ) (a.close κ) recs es := by
  induction recs with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨position, flags, k, tele, j, ix⟩ := d
    have here := h (position, flags, k, tele, j, ix) (by simp)
    simp only [hypotheses, Tm.close]
    rw [ih fun u v => h u (by simp [v])]
    congr 1
    rw [lams_close, closeTele_subst c _ _ here.1, fieldSub_close _ _ as_]
    simp only [Tm.close, Tm.close_rename c]
    rw [Tm.close_subst c, Sub.close_upN c, fieldSub_close _ _ as_,
      show ix.close κ = ix from here.2, apps_close_fixed (varSpine_close _ _), Tm.close_rename c,
      getD_close as_]

/-- the reduct of the eliminator. -/
theorem elimReduct_close (c : κ.Closed) {f : Nat} {F : Family} {C : Ctor} (h : C.Fixed κ)
    {p ms hs a method : Tm} (ps : p.IsSpine) (as_ : a.IsSpine) :
    (elimReduct f F C p ms hs a method).close κ =
      elimReduct f F C (p.close κ) (ms.close κ) (hs.close κ) (a.close κ) (method.close κ) := by
  unfold elimReduct
  simp only []
  rw [apps_close _ (hypotheses_spine _ _ _ _ _ _ _ _), apps_close _ as_,
    hypotheses_close c as_ _ (recursives_fixed _ _ h.args), spineSub_close _ ps, blank_close]

end LambdaP.Full
