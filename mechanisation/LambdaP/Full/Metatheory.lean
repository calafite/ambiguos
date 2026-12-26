/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Judgement

/-!
# renaming, substitution and functionality

lemma "substitution and definitions" of the paper: every judgement is stable
under renaming and under typed substitution, and equal substitutions give equal
results.
-/

namespace LambdaP.Full

/-! ## commutation of the declaration operations -/

/-- renaming commutes with applying to a spine. -/
theorem apps_rename (r : Ren) (s : Tm) : ∀ (f : Tm) (ks : List Bool),
    (apps f ks s).rename r = apps (f.rename r) ks (s.rename r) := by
  induction s with
  | cons a t _ ih =>
      intro f ks
      cases ks <;> simp only [apps, Tm.rename] <;> exact ih _ _
  | _ => intro f ks; cases ks <;> simp [apps, Tm.rename]

/-- substitution commutes with applying to a spine. -/
theorem apps_subst (σ : Sub) (s : Tm) : s.IsSpine → ∀ (f : Tm) (ks : List Bool),
    (apps f ks s).subst σ = apps (f.subst σ) ks (s.subst σ) := by
  induction s with
  | cons a t _ ih =>
      intro spine f ks
      cases ks <;> simp only [apps, Tm.subst] <;> exact ih spine _ _
  | nil => intro _ f ks; cases ks <;> simp [apps, Tm.subst]
  | _ => intro spine; exact spine.elim

/-- the parts of an application to a spine are scoped with it. -/
theorem apps_scoped {n : Nat} {s : Tm} : ∀ {f : Tm} {ks : List Bool}, s.IsSpine →
    (apps f ks s).Scoped n → f.Scoped n ∧ s.Scoped n := by
  induction s with
  | cons a t _ ih =>
      intro f ks spine h
      cases ks <;> obtain ⟨⟨hf, ha⟩, ht⟩ := ih spine h <;> exact ⟨hf, ha, ht⟩
  | nil => intro f ks _ h; cases ks <;> exact ⟨h, trivial⟩
  | _ => intro _ _ spine; exact spine.elim

/-- renaming keeps a spine a spine. -/
theorem Tm.IsSpine.rename {s : Tm} (h : s.IsSpine) (r : Ren) : (s.rename r).IsSpine := by
  induction s with
  | nil => trivial
  | cons a t _ ih => exact ih h
  | _ => exact h.elim

/-- the branch of a literal after renaming. -/
theorem find_rename (r : Ren) (s : Tm) (h : s.IsBranches) (v : Nat) :
    (s.rename r).find v = (s.find v).map (·.rename r) := by
  induction s with
  | nil => rfl
  | branch w b t _ ih =>
      simp only [Tm.rename, Tm.find]
      split
      · rfl
      · exact ih h.2
  | _ => exact h.elim

/-- the branch of a literal after substitution. -/
theorem find_subst (σ : Sub) (s : Tm) (h : s.IsBranches) (v : Nat) :
    (s.subst σ).find v = (s.find v).map (·.subst σ) := by
  induction s with
  | nil => rfl
  | branch w b t _ ih =>
      simp only [Tm.subst, Tm.find]
      split
      · rfl
      · exact ih h.2
  | _ => exact h.elim

/-- renaming keeps a branch list a branch list. -/
theorem Tm.IsBranches.rename {s : Tm} (h : s.IsBranches) (r : Ren) :
    (s.rename r).IsBranches := by
  induction s with
  | nil => trivial
  | branch v b t _ ih =>
      exact ⟨by rw [find_rename r _ h.2, h.1]; rfl, ih h.2⟩
  | _ => exact h.elim

/-- substitution keeps a branch list a branch list. -/
theorem Tm.IsBranches.subst {s : Tm} (h : s.IsBranches) (σ : Sub) : (s.subst σ).IsBranches := by
  induction s with
  | nil => trivial
  | branch v b t _ ih =>
      exact ⟨by rw [find_subst σ _ h.2, h.1]; rfl, ih h.2⟩
  | _ => exact h.elim

/-- renaming is substitution by variables. -/
theorem rename_eq_subst (t : Tm) : ∀ r : Ren, t.rename r = t.subst (fun n => .var (r n)) := by
  have up : ∀ r : Ren, Sub.up (fun n => .var (r n)) = fun n => .var (r.up n) := by
    intro r; funext n; cases n <;> rfl
  induction t <;> intro r <;> simp [Tm.rename, Tm.subst, *]

/-- a closed term is fixed by substitution. -/
theorem closed_subst {t : Tm} (h : t.Scoped 0) (σ : Sub) : t.subst σ = t :=
  (Tm.subst_scoped t 0 σ .var h fun _ no => absurd no (Nat.not_lt_zero _)).trans
    (Tm.subst_var t)

/-- a closed term is fixed by renaming. -/
theorem closed_rename {t : Tm} (h : t.Scoped 0) (r : Ren) : t.rename r = t := by
  rw [rename_eq_subst]; exact closed_subst h _

/-- a member of a spine after renaming. -/
theorem get_rename (r : Ren) (s : Tm) : ∀ (n : Nat) (m : Tm), s.get n = some m →
    (s.rename r).get n = some (m.rename r) := by
  induction s with
  | cons h t _ ih =>
      intro n m found
      cases n with
      | zero => cases found; rfl
      | succ n => exact ih n m found
  | _ => intro n m found; cases found

/-- a member of a spine after substitution. -/
theorem get_subst (σ : Sub) (s : Tm) : ∀ (n : Nat) (m : Tm), s.get n = some m →
    (s.subst σ).get n = some (m.subst σ) := by
  induction s with
  | cons h t _ ih =>
      intro n m found
      cases n with
      | zero => cases found; rfl
      | succ n => exact ih n m found
  | _ => intro n m found; cases found

/-- renaming the substitution of a spine. -/
theorem spineSub_rename (r : Ren) (s : Tm) : ∀ (b : Sub),
    (fun n => (s.spineSub b n).rename r) = (s.rename r).spineSub (fun n => (b n).rename r) := by
  induction s with
  | cons h t _ ih =>
      intro b
      simp only [Tm.spineSub, Tm.rename]
      rw [ih]
      congr 1
      funext n; cases n <;> rfl
  | _ => intro b; rfl

/-- substituting in the substitution of a spine. -/
theorem spineSub_subst' (σ : Sub) (s : Tm) : s.IsSpine → ∀ (b : Sub),
    (fun n => (s.spineSub b n).subst σ) = (s.subst σ).spineSub (fun n => (b n).subst σ) := by
  induction s with
  | cons h t _ ih =>
      intro spine b
      simp only [Tm.spineSub, Tm.subst]
      rw [ih spine]
      congr 1
      funext n; cases n <;> rfl
  | nil => intro _ b; rfl
  | _ => intro spine; exact spine.elim

/-- renaming the substitution of a constructor's fields. -/
theorem fieldSub_rename (r : Ren) (es : List Entry) : ∀ (a : Tm) (b : Sub),
    (fun n => (fieldSub es a b n).rename r) =
      fieldSub es (a.rename r) (fun n => (b n).rename r) := by
  induction es with
  | nil => intro a b; rfl
  | cons e es ih =>
      intro a b
      cases a <;> try rfl
      case cons h t =>
        simp only [fieldSub, Tm.rename]
        rw [ih]
        congr 1
        cases e.binds with
        | true => funext n; cases n <;> rfl
        | false => rfl

/-- substituting in the substitution of a constructor's fields. -/
theorem fieldSub_subst (σ : Sub) (es : List Entry) : ∀ (a : Tm), a.IsSpine → ∀ (b : Sub),
    (fun n => (fieldSub es a b n).subst σ) =
      fieldSub es (a.subst σ) (fun n => (b n).subst σ) := by
  induction es with
  | nil => intro a _ b; rfl
  | cons e es ih =>
      intro a spine b
      cases a <;> try exact spine.elim
      case nil => rfl
      case cons h t =>
        simp only [fieldSub, Tm.subst]
        rw [ih t spine]
        congr 1
        cases e.binds with
        | true => funext n; cases n <;> rfl
        | false => rfl

/-- renaming after a substitution under several binders. -/
theorem upN_rename (r : Ren) (σ : Sub) (n : Nat) :
    (fun i => (Sub.upN n σ i).rename (Ren.upN n r)) = Sub.upN n (fun i => (σ i).rename r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Sub.upN, Ren.upN]; rw [Sub.ren_up, ih]

/-- substituting after a substitution under several binders. -/
theorem upN_subst (τ σ : Sub) (n : Nat) :
    (fun i => (Sub.upN n σ i).subst (Sub.upN n τ)) = Sub.upN n (fun i => (σ i).subst τ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Sub.upN]; rw [Sub.up_comp, ih]

/-- a term renamed after substitution under several binders. -/
theorem subst_upN_rename (t : Tm) (r : Ren) (σ : Sub) (n : Nat) :
    (t.subst (Sub.upN n σ)).rename (Ren.upN n r) =
      t.subst (Sub.upN n (fun i => (σ i).rename r)) := by
  rw [Tm.rename_subst, upN_rename]

/-- a term substituted twice under several binders. -/
theorem subst_upN_subst (t : Tm) (τ σ : Sub) (n : Nat) :
    (t.subst (Sub.upN n σ)).subst (Sub.upN n τ) =
      t.subst (Sub.upN n (fun i => (σ i).subst τ)) := by
  rw [Tm.subst_subst, upN_subst]

/-- moving over binders commutes with renaming under them. -/
theorem weaken_rename (t : Tm) (r : Ren) (n : Nat) :
    (t.rename (· + n)).rename (Ren.upN n r) = (t.rename r).rename (· + n) := by
  have key : ∀ i, Ren.upN n r (i + n) = r i + n := by
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
        intro i
        show Ren.upN n r (i + n) + 1 = r i + (n + 1)
        rw [ih]; omega
  rw [Tm.rename_rename, Tm.rename_rename]
  congr 1
  funext i; exact key i

/-- moving over binders commutes with substitution under them. -/
theorem weaken_subst (t : Tm) (σ : Sub) (n : Nat) :
    (t.rename (· + n)).subst (Sub.upN n σ) = (t.subst σ).rename (· + n) := by
  have key : ∀ i, Sub.upN n σ (i + n) = (σ i).rename (· + n) := by
    induction n with
    | zero =>
        intro i
        have same : (fun j : Nat => j + 0) = id := rfl
        show σ i = (σ i).rename (· + 0)
        have identity : ∀ (u : Tm) (r : Ren), (∀ j, r j = j) → u.rename r = u := by
          intro u r fixed
          have : r = fun j => j := funext fixed
          subst this
          have h := Tm.subst_var u
          have e : ∀ (v : Tm), v.rename (fun j => j) = v := by
            intro v
            have up : Ren.up (fun j => j) = fun j => j := by funext j; cases j <;> rfl
            induction v <;> simp [Tm.rename, *]
          exact e u
        exact (identity _ _ fun _ => rfl).symm
    | succ n ih =>
        intro i
        show (Sub.upN n σ (i + n)).rename Nat.succ = (σ i).rename (· + (n + 1))
        rw [ih, Tm.rename_rename]
        congr 1
  rw [Tm.subst_rename, Tm.rename_subst]
  congr 1
  funext i; exact key i

/-- the variables bound by the binders are fixed. -/
theorem upN_below (σ : Sub) : ∀ (n i : Nat), i < n → Sub.upN n σ i = .var i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
      intro i h
      cases i with
      | zero => rfl
      | succ i =>
          show (Sub.upN n σ i).rename Nat.succ = .var (i + 1)
          rw [ih i (by omega)]; rfl

/-- a renaming under binders fixes the bound variables. -/
theorem upN_below_ren (r : Ren) : ∀ (n i : Nat), i < n → Ren.upN n r i = i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
      intro i h
      cases i with
      | zero => rfl
      | succ i =>
          show Ren.upN n r i + 1 = i + 1
          rw [ih i (by omega)]

/-- the spine of bound variables is fixed by renaming. -/
theorem varSpine_rename (r : Ren) (m : Nat) : ∀ n, n ≤ m →
    (varSpine n 0).rename (Ren.upN m r) = varSpine n 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      simp only [varSpine, Tm.rename, Nat.zero_add]
      rw [upN_below_ren r m n (by omega), ih (by omega)]

/-- the spine of bound variables is fixed by substitution. -/
theorem varSpine_subst (σ : Sub) (m : Nat) : ∀ n, n ≤ m →
    (varSpine n 0).subst (Sub.upN m σ) = varSpine n 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      simp only [varSpine, Tm.subst, Nat.zero_add]
      rw [upN_below σ m n (by omega), ih (by omega)]

/-- abstractions over a substituted telescope, renamed. -/
theorem lams_rename (r : Ren) (σ : Sub) : ∀ (tele : List (Bool × Tm)) (t : Nat) (body : Tm),
    (lams (substTele σ t tele) body).rename (Ren.upN t r) =
      lams (substTele (fun i => (σ i).rename r) t tele)
        (body.rename (Ren.upN (t + tele.length) r)) := by
  intro tele
  induction tele with
  | nil => intro t body; rfl
  | cons e rest ih =>
      intro t body
      obtain ⟨k, a⟩ := e
      simp only [substTele, lams, Tm.rename, List.length_cons]
      rw [subst_upN_rename]
      have := ih (t + 1) body
      rw [show t + 1 + rest.length = t + (rest.length + 1) by omega] at this
      exact congrArg _ this

/-- abstractions over a substituted telescope, substituted. -/
theorem lams_subst (τ σ : Sub) : ∀ (tele : List (Bool × Tm)) (t : Nat) (body : Tm),
    (lams (substTele σ t tele) body).subst (Sub.upN t τ) =
      lams (substTele (fun i => (σ i).subst τ) t tele)
        (body.subst (Sub.upN (t + tele.length) τ)) := by
  intro tele
  induction tele with
  | nil => intro t body; rfl
  | cons e rest ih =>
      intro t body
      obtain ⟨k, a⟩ := e
      simp only [substTele, lams, Tm.subst, List.length_cons]
      rw [subst_upN_subst]
      have := ih (t + 1) body
      rw [show t + 1 + rest.length = t + (rest.length + 1) by omega] at this
      exact congrArg _ this

/-- renaming the recursion hypotheses. -/
theorem hypotheses_rename (r : Ren) (f : Nat) (p ms hs : Tm) (b : Sub) (a : Tm)
    (spine : a.IsSpine) :
    ∀ (recs : List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm)) (es : List Entry),
      (hypotheses f p ms hs b a recs es).rename r =
        hypotheses f (p.rename r) (ms.rename r) (hs.rename r) (fun i => (b i).rename r)
          (a.rename r) recs es := by
  have member : ∀ n, ((a.rename r).get n).getD .nil = ((a.get n).getD .nil).rename r := by
    have h : ∀ (s : Tm), s.IsSpine → ∀ n,
        ((s.rename r).get n).getD .nil = ((s.get n).getD .nil).rename r := by
      intro s
      induction s with
      | nil => intro _ n; rfl
      | cons x t _ ih => intro sp n; cases n with
        | zero => rfl
        | succ n => exact ih sp n
      | _ => intro sp; exact sp.elim
    exact h a spine
  intro recs
  induction recs with
  | nil => intro es; rfl
  | cons rec rest ih =>
      intro es
      obtain ⟨position, flags, k, tele, m, indices⟩ := rec
      simp only [hypotheses, Tm.rename, ih]
      congr 1
      have shape := lams_rename r (fieldSub (es.take position) a b) tele 0
      simp only [Ren.upN, Nat.zero_add] at shape
      rw [shape, fieldSub_rename]
      congr 1
      simp only [Tm.rename, weaken_rename, subst_upN_rename, apps_rename, member]
      rw [varSpine_rename r tele.length tele.length (Nat.le_refl _)]
      rw [← fieldSub_rename]

/-- substituting in the recursion hypotheses. -/
theorem hypotheses_subst (σ : Sub) (f : Nat) (p ms hs : Tm) (b : Sub) (a : Tm)
    (spine : a.IsSpine) :
    ∀ (recs : List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm)) (es : List Entry),
      (hypotheses f p ms hs b a recs es).subst σ =
        hypotheses f (p.subst σ) (ms.subst σ) (hs.subst σ) (fun i => (b i).subst σ)
          (a.subst σ) recs es := by
  have member : ∀ (s : Tm), s.IsSpine → ∀ n,
      ((s.subst σ).get n).getD .nil = ((s.get n).getD .nil).subst σ ∧
        ((s.get n).getD .nil).subst σ = ((s.get n).getD .nil).subst σ := by
    intro s
    induction s with
    | nil => intro _ n; exact ⟨rfl, rfl⟩
    | cons x t _ ih => intro sp n; cases n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n => exact ih sp n
    | _ => intro sp; exact sp.elim
  have variables : ∀ n, (varSpine n 0).IsSpine := by
    have h : ∀ n o, (varSpine n o).IsSpine := by
      intro n
      induction n with
      | zero => intro o; trivial
      | succ n ih => intro o; exact ih o
    exact fun n => h n 0
  intro recs
  induction recs with
  | nil => intro es; rfl
  | cons rec rest ih =>
      intro es
      obtain ⟨position, flags, k, tele, m, indices⟩ := rec
      simp only [hypotheses, Tm.subst, ih]
      congr 1
      have shape := lams_subst σ (fieldSub (es.take position) a b) tele 0
      simp only [Sub.upN, Nat.zero_add] at shape
      rw [shape, fieldSub_subst σ _ a spine]
      congr 1
      simp only [Tm.subst, weaken_subst, subst_upN_subst, (member a spine _).1]
      rw [apps_subst _ _ (variables _), weaken_subst,
        varSpine_subst σ tele.length tele.length (Nat.le_refl _), fieldSub_subst σ _ a spine]

/-- renaming the reduct of the eliminator. -/
theorem elimReduct_rename (r : Ren) (f : Nat) (F : Family) (C : Ctor) (p ms hs a method : Tm)
    (_ps : p.IsSpine) (as_ : a.IsSpine) :
    (elimReduct f F C p ms hs a method).rename r =
      elimReduct f F C (p.rename r) (ms.rename r) (hs.rename r) (a.rename r)
        (method.rename r) := by
  unfold elimReduct
  simp only [apps_rename, hypotheses_rename r f p ms hs _ a as_]
  rw [spineSub_rename]
  rfl

/-- the recursion hypotheses form a spine. -/
theorem hypotheses_spine (f : Nat) (p ms hs : Tm) (b : Sub) (a : Tm) :
    ∀ recs es, (hypotheses f p ms hs b a recs es).IsSpine := by
  intro recs
  induction recs with
  | nil => intro es; trivial
  | cons rec rest ih =>
      intro es
      obtain ⟨position, flags, k, tele, m, indices⟩ := rec
      exact ih es

/-- substituting in the reduct of the eliminator. -/
theorem elimReduct_subst (σ : Sub) (f : Nat) (F : Family) (C : Ctor) (p ms hs a method : Tm)
    (ps : p.IsSpine) (as_ : a.IsSpine) :
    (elimReduct f F C p ms hs a method).subst σ =
      elimReduct f F C (p.subst σ) (ms.subst σ) (hs.subst σ) (a.subst σ)
        (method.subst σ) := by
  unfold elimReduct
  simp only []
  rw [apps_subst σ _ (hypotheses_spine _ _ _ _ _ _ _ _), apps_subst σ _ as_,
    hypotheses_subst σ f p ms hs _ a as_, spineSub_subst' σ p ps]
  rfl

/-- renaming the indices of a constructed value. -/
theorem resultIndices_rename (r : Ren) (f : Nat) (F : Family) (C : Ctor) (p a : Tm) :
    (resultIndices f F C p a).rename r = resultIndices f F C (p.rename r) (a.rename r) := by
  unfold resultIndices
  rw [Tm.rename_subst, fieldSub_rename, spineSub_rename]
  rfl

/-- substituting in the indices of a constructed value. -/
theorem resultIndices_subst (σ : Sub) (f : Nat) (F : Family) (C : Ctor) (p a : Tm)
    (ps : p.IsSpine) (as_ : a.IsSpine) :
    (resultIndices f F C p a).subst σ = resultIndices f F C (p.subst σ) (a.subst σ) := by
  unfold resultIndices
  rw [Tm.subst_subst, fieldSub_subst σ _ a as_, spineSub_subst' σ p ps]
  rfl

/-- renaming an instantiated telescope entry. -/
theorem instSpine_rename (r : Ren) (t s : Tm) :
    (t.instSpine s).rename r = t.instSpine (s.rename r) := by
  unfold Tm.instSpine
  rw [Tm.rename_subst, spineSub_rename]
  rfl

/-- substituting in an instantiated telescope entry. -/
theorem instSpine_subst (σ : Sub) (t s : Tm) (spine : s.IsSpine) :
    (t.instSpine s).subst σ = t.instSpine (s.subst σ) := by
  unfold Tm.instSpine
  rw [Tm.subst_subst, spineSub_subst' σ s spine]
  rfl

end LambdaP.Full
