/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.RealCases

/-!
# values of argument tuples
-/

namespace LambdaP.Full

/-- the kernel and model facts available for a plain ambient signature. -/
structure PlainWorld (S : Signature) (R : Runtime) : Prop where
  sig : Ordered S
  plain : ∀ f F, S.families f = some F → F.Plain

/-- the kernel and model facts available when every family is flat: recursive fields without
binders, any parameters, indices, constructor results, dependent field types and marks. a model of
the ambient signature is assumed. -/
structure FlatWorld (S : Signature) (R : Runtime) : Prop where
  sig : Ordered S
  model : Interprets S S R
  flat : ∀ f F, S.families f = some F → F.Flat

/-- a plain world is a flat world. -/
theorem PlainWorld.toFlat {S : Signature} {R : Runtime} (h : PlainWorld S R) :
    FlatWorld S R :=
  ⟨h.sig, h.sig.plainModel h.plain R, fun f F found => (h.plain f F found).shallow.flat⟩

/-- the fundamental lemma for a closed field judgement. -/
theorem Interprets.fields {S : Signature} {R : Runtime} {a : Tm} {es : List Entry} {b : Sub}
    (model : Interprets S S R) (ty : Judg S [] (.fields a es b)) : SpineAt S R es b a a a := by
  have h : LinkedFields S R [] es b a a := model ty
  have out := h (ρ := Tm.var) (σ := Tm.var) (τ := Tm.var) .nil .nil
  simpa only [Tm.subst_var] using out

/-- a realised tuple at a dependent telescope with all entries retained. -/
inductive Values (S : Signature) (R : Runtime) : List Entry → Sub → Tm → Val → Prop where
  | nil {b} : Values S R [] b .nil .nil
  | cons {e es b x s w v} : Typed S x (e.type.subst b) → Real S R (e.type.subst b) x w →
      Values S R es (if e.binds then Sub.cons x b else b) s v →
      Values S R (e :: es) b (.cons x s) (.pair w v)

/-- a realised tuple of constructor fields: a retained field has its realiser in the runtime
tuple, an omitted field is only typed and contributes nothing to the tuple. -/
inductive Fielded (S : Signature) (R : Runtime) : List Entry → Sub → Tm → Val → Prop where
  | nil {b} : Fielded S R [] b .nil .nil
  | kept {e es b x s w v} : e.kept = true → Typed S x (e.type.subst b) →
      Real S R (e.type.subst b) x w →
      Fielded S R es (if e.binds then Sub.cons x b else b) s v →
      Fielded S R (e :: es) b (.cons x s) (.pair w v)
  | dropped {e es b x s v} : e.kept = false → Typed S x (e.type.subst b) →
      Fielded S R es (if e.binds then Sub.cons x b else b) s v →
      Fielded S R (e :: es) b (.cons x s) v

/-- each member of a source spine has the open realisation property. -/
inductive RealFields (U S : Signature) (R : Runtime) (Γ : Ctx) :
    Tm → List Entry → Sub → Prop where
  | nil {b} : RealFields U S R Γ .nil [] b
  | cons {a s e es b} : Judg S Γ (.typed a (e.type.subst b)) →
      RealTerm U S R Γ a (e.type.subst b) →
      RealFields U S R Γ s es (if e.binds then Sub.cons a b else b) →
      RealFields U S R Γ (.cons a s) (e :: es) b

variable {U S : Signature} {R : Runtime} {Γ : Ctx} {es : List Entry} {b σ : Sub}
  {t : Tm} {v env : Val} {ρ : Layout} {e : Expr} {i n : Nat}

/-- the ambient model interprets every judgement. -/
theorem PlainWorld.model (h : PlainWorld S R) : Interprets S S R :=
  h.sig.plainModel h.plain R

/-- the chosen meanings interpret the declared types of every ambient family. -/
theorem PlainWorld.presentation {f F} (h : PlainWorld S R) (found : S.families f = some F) :
    Nonempty (Presentation S R f F) :=
  (h.sig.checked.family found).presentation (.refl _) h.model found

/-- the chosen meanings interpret the declared types of every ambient family of a direct world. -/
theorem FlatWorld.presentation {f F} (h : FlatWorld S R) (found : S.families f = some F) :
    Nonempty (Presentation S R f F) :=
  (h.sig.checked.family found).presentation (.refl _) h.model found

/-- a realised tuple with omissions is a typed tuple. -/
theorem Fielded.typed (h : Fielded S R es b t v) : Judg S [] (.fields t es b) := by
  induction h with
  | nil => exact .nil
  | kept _ ty _ _ ih | dropped _ ty _ ih => exact .cons ty ih

/-- a tuple of retained entries is a tuple with omissions. -/
theorem Values.fielded (h : Values S R es b t v) (all : ∀ e ∈ es, e.kept = true) :
    Fielded S R es b t v := by
  induction h with
  | nil => exact .nil
  | @cons e es b x s w v ty real _ ih =>
    exact .kept (all e (List.mem_cons_self ..)) ty real
      (ih fun y m => all y (List.mem_cons_of_mem _ m))

/-- discard the realisers of a tuple. -/
theorem Values.typed (h : Values S R es b t v) : Judg S [] (.fields t es b) := by
  induction h with
  | nil => exact .nil
  | cons ty _ _ ih => exact .cons ty ih

/-- a source spine with the open realisation property is typed. -/
theorem RealFields.typed (h : RealFields U S R Γ t es b) : Judg S Γ (.fields t es b) := by
  induction h with
  | nil => exact .nil
  | cons ty _ _ ih => exact .cons ty ih

/-- ordinary argument erasure pairs the value of each expression with the tail. -/
theorem RealFields.tuple (h : RealFields U S R Γ t es b)
    (sub : SubTyped S σ Γ []) (supply : Supplies S R Γ σ ρ env)
    (er : eraseWith U totalName ρ .term t = some e) (run : Eval R env e n i v) :
    Values S R es (fun j => (b j).subst σ) (t.subst σ) v := by
  induction h generalizing e n i v with
  | nil => cases er; cases run; exact .nil
  | cons ty head _ ih =>
    rw [eraseWith] at er
    obtain ⟨_, _, eh, et, rfl⟩ := binaryCode er
    cases run with
    | pair a s =>
      have x := ty.subst sub
      have w := head sub supply eh _ _ _ a
      have rest := ih et s
      simp only [Form.subst, Tm.subst_subst] at x w
      rw [base_subst] at rest
      exact .cons x w rest

/-- the marks of the entries of a constructor are the marks of its arguments. -/
theorem entries_kept (f n o : Nat) (args : List Arg) :
    (entries f n o args).map Entry.kept = args.map Arg.kept := by
  induction args generalizing o with
  | nil => rfl
  | cons a rest ih => simp only [entries, List.map_cons, ih]

/-- if every argument is retained then so is every entry. -/
theorem entries_all_kept {f n o : Nat} {args : List Arg} (all : ∀ a ∈ args, a.kept = true) :
    ∀ e ∈ entries f n o args, e.kept = true := by
  intro e he
  have mem : e.kept ∈ (entries f n o args).map Entry.kept := List.mem_map_of_mem he
  rw [entries_kept] at mem
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact all a ha

/-- field erasure keeps the values of the retained entries and drops the others. -/
theorem RealFields.fielded (h : RealFields U S R Γ t es b)
    (sub : SubTyped S σ Γ []) (supply : Supplies S R Γ σ ρ env)
    (er : eraseWith U totalName ρ (.fields (es.map Entry.kept)) t = some e)
    (run : Eval R env e n i v) :
    Fielded S R es (fun j => (b j).subst σ) (t.subst σ) v := by
  induction h generalizing e n i v with
  | nil => cases er; cases run; exact .nil
  | @cons a s en es b ty head _ ih =>
    have x := ty.subst sub
    simp only [Form.subst, Tm.subst_subst] at x
    cases hk : en.kept with
    | false =>
      rw [List.map_cons, hk, eraseWith] at er
      have rest := ih er run
      rw [base_subst] at rest
      exact .dropped hk x rest
    | true =>
      rw [List.map_cons, hk, eraseWith] at er
      obtain ⟨_, _, eh, et, rfl⟩ := binaryCode er
      cases run with
      | pair a s =>
        have w := head sub supply eh _ _ _ a
        simp only [Tm.subst_subst] at w
        have rest := ih et s
        rw [base_subst] at rest
        exact .kept hk x w rest

/-- fields with no omissions have the same translation as an argument tuple. -/
theorem RealFields.allKept (h : RealFields U S R Γ t es b) {marks : List Bool}
    (size : marks.length = es.length) (all : ∀ k ∈ marks, k = true)
    (er : eraseWith U totalName ρ (.fields marks) t = some e) :
    eraseWith U totalName ρ .term t = some e := by
  induction h generalizing marks e with
  | nil => cases marks <;> first | exact er | cases size
  | cons _ _ _ ih =>
    cases marks with
    | nil => cases size
    | cons k ks =>
      have same := all k (by simp)
      subst k
      rw [eraseWith] at er
      obtain ⟨_, _, eh, et, rfl⟩ := binaryCode er
      have tail := ih (Nat.succ.inj size) (fun k m => all k (List.mem_cons_of_mem _ m)) et
      rw [eraseWith, eh, tail]
      rfl

/-- reading any entry of a realised nonbinding telescope. -/
theorem Values.get {x : Entry} (h : Values S R es b t v)
    (fixed : ∀ e ∈ es, e.binds = false) (slot : es[i]? = some x) :
    ∃ a w, t.get i = some a ∧ v.look i = some w ∧
      Typed S a (x.type.subst b) ∧ Real S R (x.type.subst b) a w := by
  induction h generalizing i with
  | nil => cases slot
  | @cons e es b a s w v ty real rest ih =>
    cases i with
    | zero => cases slot; exact ⟨a, w, rfl, rfl, ty, real⟩
    | succ i =>
      have out := ih (fun y m => fixed y (List.mem_cons_of_mem _ m)) (i := i) slot
      rw [ite_eq_right (by simp [fixed e (by simp)])] at out
      exact out

end LambdaP.Full
