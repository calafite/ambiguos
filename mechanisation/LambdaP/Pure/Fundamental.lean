/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Pure.Model
import LambdaP.Pure.Typing

/-!
# the fundamental lemma

every derivable judgement holds in the model, at every closing substitution by
semantically good terms, and the erasure of the term realises it.
-/

namespace LambdaP.Pure

/-- the substitution sends every variable to a good term of its type. -/
def Valid (Γ : Ctx) (σ : Sub) : Prop :=
  ∀ n A, Lookup Γ n A → ∃ i S, InterpAt i (A.subst σ) S ∧ S.good (σ n)

/-- the runtime environment realises the kept variables. -/
def Env (marks : List Bool) (Γ : Ctx) (σ : Sub) (ρ : Val) : Prop :=
  ∀ n A, Lookup Γ n A → marks[n]? = some true → ∀ i S, InterpAt i (A.subst σ) S →
    ∃ w, ρ.look (position marks n) = some w ∧ S.real (σ n) w

/-- the meaning of a typing judgement. -/
def Holds (Γ : Ctx) (t A : Tm) : Prop :=
  ∀ σ, Valid Γ σ → ∃ i S, InterpAt i (A.subst σ) S ∧ S.good (t.subst σ) ∧
    ∀ marks ρ, Erasable marks t → Env marks Γ σ ρ →
      Realises ρ (erase marks t) S (t.subst σ)

/-- extends a valid substitution. -/
theorem Valid.cons {Γ σ A a i S} (valid : Valid Γ σ) (type : InterpAt i (A.subst σ) S)
    (good : S.good a) : Valid (A :: Γ) (Sub.cons a σ) := by
  intro n B found
  cases found with
  | here => exact ⟨i, S, by rw [Tm.shift_subst_cons]; exact type, good⟩
  | there deeper =>
      obtain ⟨j, T, h, g⟩ := valid _ _ deeper
      exact ⟨j, T, by rw [Tm.shift_subst_cons]; exact h, g⟩

/-- extends an environment at a kept binder. -/
theorem Env.kept {marks Γ σ ρ A a w i S} (env : Env marks Γ σ ρ)
    (type : InterpAt i (A.subst σ) S) (real : S.real a w) :
    Env (true :: marks) (A :: Γ) (Sub.cons a σ) (.pair w ρ) := by
  intro n B found kept j T h
  cases found with
  | here =>
      rw [Tm.shift_subst_cons] at h
      have same := InterpAt.unique type h (Conv.refl _)
      subst same
      exact ⟨w, rfl, real⟩
  | there deeper =>
      rw [Tm.shift_subst_cons] at h
      exact env _ _ deeper (by simpa using kept) j T h

/-- extends an environment at a dropped binder. -/
theorem Env.dropped {marks Γ σ ρ A a} (env : Env marks Γ σ ρ) :
    Env (false :: marks) (A :: Γ) (Sub.cons a σ) ρ := by
  intro n B found kept j T h
  cases found with
  | here => simp at kept
  | there deeper =>
      rw [Tm.shift_subst_cons] at h
      exact env _ _ deeper (by simpa using kept) j T h

/-- the universe interprets only the universe. -/
theorem interp_sort {i j S} (h : InterpAt i (.sort j) S) : j < i ∧ S = univSem j := by
  refine ⟨?_, InterpAt.unique h (InterpAt.univ (Nat.lt_succ_self j)) (Conv.refl _)⟩
  rw [interpAt_eq] at h
  cases h with
  | sort lower c =>
      obtain ⟨_, same, _⟩ := c.head rfl rfl
      subst same; exact lower
  | bool c | nat c | void c | id c | pi c _ _ | tree c _ _ =>
      exact absurd (c.head rfl rfl).1 (by simp)

/-- a term of a universe denotes a type of that level. -/
theorem Holds.type {Γ A j σ} (h : Holds Γ A (.sort j)) (valid : Valid Γ σ) :
    ∃ S, InterpAt j (A.subst σ) S := by
  obtain ⟨i, S, interp, good, _⟩ := h σ valid
  obtain ⟨_, same⟩ := interp_sort interp
  subst same
  exact good

/-- the meaning of a judgement at any interpretation of its type. -/
theorem Holds.at {Γ t A σ j T} (h : Holds Γ t A) (valid : Valid Γ σ)
    (type : InterpAt j (A.subst σ) T) :
    T.good (t.subst σ) ∧ ∀ marks ρ, Erasable marks t → Env marks Γ σ ρ →
      Realises ρ (erase marks t) T (t.subst σ) := by
  obtain ⟨i, S, interp, good, real⟩ := h σ valid
  have same := InterpAt.unique interp type (Conv.refl _)
  subst same
  exact ⟨good, real⟩

/-- the interpretation of a product is a semantic product. -/
theorem interp_pi {i k B C S} (h : InterpAt i (.pi k B C) S) :
    ∃ SB F, InterpAt i B SB ∧ (∀ a, SB.good a → InterpAt i (C.inst a) (F a)) ∧
      S = piSem k SB F := by
  rw [interpAt_eq] at h ⊢
  cases h with
  | @pi _ k' B' C' SB F c dom fam =>
      obtain ⟨_, mark, parts⟩ := c.head rfl rfl
      have same : k = k' := by cases k <;> cases k' <;> first | rfl | simp at mark
      subst same
      obtain ⟨domains, codomains⟩ := parts.two
      have h₁ : InterpAt i B SB := InterpAt.conv (by rw [interpAt_eq]; exact dom) domains
      refine ⟨SB, F, by rw [← interpAt_eq]; exact h₁, fun a ga => ?_, rfl⟩
      exact Interp.conv (fam a ga) (codomains.subst _)
  | bool c | nat c | void c | id c | sort _ c | tree c _ _ =>
      exact absurd (c.head rfl rfl).1 (by decide)

/-- the meaning of a product type from the meanings of its parts. -/
theorem pi_type {k : Bool} {A B : Tm} {i j SA} (domain : InterpAt i A SA)
    (family : ∀ a, SA.good a → ∃ S, InterpAt j (B.inst a) S) :
    ∃ F, InterpAt (max i j) (.pi k A B) (piSem k SA F) ∧
      ∀ a, SA.good a → InterpAt j (B.inst a) (F a) := by
  classical
  let F : Tm → Sem := fun a => if h : SA.good a then (family a h).choose else voidSem
  have good : ∀ a, SA.good a → InterpAt j (B.inst a) (F a) := by
    intro a ga
    simp only [F, dite_eq_left ga]
    exact (family a ga).choose_spec
  refine ⟨F, ?_, good⟩
  have h₁ := domain.lift (Nat.le_max_left i j)
  rw [interpAt_eq] at h₁ ⊢
  refine .pi (Conv.refl _) h₁ fun a ga => ?_
  rw [← interpAt_eq]
  exact (good a ga).lift (Nat.le_max_right i j)

/-- the meaning of a type of trees from the meanings of its parts. -/
theorem tree_type {A B : Tm} {i j SA} (domain : InterpAt i A SA)
    (family : ∀ a, SA.good a → ∃ S, InterpAt j (.app true B a) S) :
    ∃ F, InterpAt (max i j) (.wty A B) (treeSem SA F) ∧
      ∀ a, SA.good a → InterpAt j (.app true B a) (F a) := by
  classical
  let F : Tm → Sem := fun a => if h : SA.good a then (family a h).choose else voidSem
  have good : ∀ a, SA.good a → InterpAt j (.app true B a) (F a) := by
    intro a ga
    simp only [F, dite_eq_left ga]
    exact (family a ga).choose_spec
  refine ⟨F, ?_, good⟩
  have h₁ := domain.lift (Nat.le_max_left i j)
  rw [interpAt_eq] at h₁ ⊢
  refine .tree (Conv.refl _) h₁ fun a ga => ?_
  rw [← interpAt_eq]
  exact (good a ga).lift (Nat.le_max_right i j)

/-- a family over a semantic type, valued in a universe. -/
theorem family_type {B A : Tm} {σ : Sub} {i j SA} {G : Ctx}
    (h : Holds G B (.pi true A (.sort j))) (valid : Valid G σ)
    (domain : InterpAt i (A.subst σ) SA) :
    ∀ a, SA.good a → ∃ S, InterpAt j (.app true (B.subst σ) a) S := by
  intro a ga
  obtain ⟨l, S, interp, good, _⟩ := h σ valid
  obtain ⟨SB, F, dom, fam, same⟩ := interp_pi interp
  subst same
  have eq := InterpAt.unique domain dom (Conv.refl _)
  subst eq
  have univ := (interp_sort (fam a ga)).2
  have result := good a ga
  rw [univ] at result
  exact result

/-- inverts a run of the recursor of natural numbers. -/
theorem natrec_run {ρ ez es en s u v}
    (run : Eval machine ρ (.app (.app (.app (.glob (.total 0)) ez) es) en) s u v) :
    ∃ vz vs vn, (∃ a b, Eval machine ρ ez a b vz) ∧ (∃ a b, Eval machine ρ es a b vs) ∧
      (∃ a b, Eval machine ρ en a b vn) ∧
      ∃ a b, Eval machine (.pair vn (.pair vs (.pair vz .nil))) natCase a b v := by
  cases run with
  | app f₃ a₃ b₃ =>
    cases f₃ with
    | app f₂ a₂ b₂ =>
      cases f₂ with
      | app f₁ a₁ b₁ =>
        cases f₁ with
        | glob found body =>
          cases found
          cases body
          cases b₁
          cases b₂
          exact ⟨_, _, _, ⟨_, _, a₁⟩, ⟨_, _, a₂⟩, ⟨_, _, a₃⟩, _, _, b₃⟩

/-- inverts a run of the recursor of trees. -/
theorem wrec_run {ρ es ew s u v}
    (run : Eval machine ρ (.app (.app (.glob (.total 1)) es) ew) s u v) :
    ∃ vs vw, (∃ a b, Eval machine ρ es a b vs) ∧ (∃ a b, Eval machine ρ ew a b vw) ∧
      ∃ a b, Eval machine (.pair vw (.pair vs .nil)) treeCase a b v := by
  cases run with
  | app f₂ a₂ b₂ =>
    cases f₂ with
    | app f₁ a₁ b₁ =>
      cases f₁ with
      | glob found body =>
        cases found
        cases body
        cases b₁
        exact ⟨_, _, ⟨_, _, a₁⟩, ⟨_, _, a₂⟩, _, _, b₂⟩

/-- the realiser of a numeral is a numeral. -/
theorem NatReal.good {a v} (h : NatReal a v) : NatGood a := by
  induction h with
  | zero c => exact .zero c
  | succ c _ ih => exact .succ c ih

/-- the realiser of a tree is a tree. -/
theorem TreeReal.good {dom fam a v} (h : TreeReal dom fam a v) : TreeGood dom fam a := by
  cases h with
  | sup c ga _ goods _ => exact .sup c ga goods

/-- reverses the instantiation of a shifted term. -/
theorem Tm.shift_inst (t a : Tm) : t.shift.subst (Sub.cons a Tm.var) = t := by
  rw [Tm.shift_subst_cons, Tm.subst_var]

/-- substitution into an instantiated term. -/
theorem Tm.inst_subst (B a : Tm) (σ : Sub) :
    (B.inst a).subst σ = B.subst (Sub.cons (a.subst σ) σ) := by
  rw [Tm.subst_inst, Tm.subst_up_inst]

/-- substitution commutes with the type of the successor method. -/
theorem succType_subst (P : Tm) (σ : Sub) :
    (succType P).subst σ = succType (P.subst σ) := by
  simp only [succType, Tm.subst, Tm.shift_subst_up]
  rfl

/-- substitution commutes with the type of the tree step. -/
theorem stepType_subst (P A B : Tm) (σ : Sub) :
    (stepType P A B).subst σ = stepType (P.subst σ) (A.subst σ) (B.subst σ) := by
  simp only [stepType, Tm.subst, Tm.shift_subst_up]
  rfl

/-- the semantics of the successor method at a numeral. -/
theorem succ_method {P : Tm} {l i : Nat} {SN : Sem} {G : Tm → Sem} {m : Tm} {Sm : Sem} (natType : InterpAt l .nat SN)
    (family : ∀ a, SN.good a → InterpAt l
      ((Tm.pi true (.app true P.shift (.var 0))
        (.app true P.shift.shift (.succ (.var 1)))).inst a) (G a))
    (domain : SN = natSem) (gm : NatGood m) (typeM : InterpAt i (.app true P m) Sm) :
    ∃ H, G m = piSem true Sm H ∧
      ∀ r, Sm.good r → InterpAt l (.app true P (.succ m)) (H r) := by
  subst domain
  have at_m := family m gm
  have first : (Tm.pi true (.app true P.shift (.var 0))
        (.app true P.shift.shift (.succ (.var 1)))).inst m =
      .pi true (.app true P m) (.app true P.shift (.succ m.shift)) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_up, Tm.shift_inst]
    rfl
  rw [first] at at_m
  obtain ⟨SD, H, dom, fam, eq⟩ := interp_pi at_m
  have d := InterpAt.unique typeM dom (Conv.refl _)
  subst d
  refine ⟨H, eq, fun r gr => ?_⟩
  have out := fam r gr
  have second : (Tm.app true P.shift (.succ m.shift)).inst r = .app true P (.succ m) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_inst]
  rwa [second] at out

/-- the semantics of the tree step at a label and its children. -/
theorem tree_step {P A B a g : Tm} {l : Nat} {SA : Sem} {F G₁ : Tm → Sem}
    (family : ∀ x, SA.good x → InterpAt l
      ((Tm.pi true (.pi true (.app true B.shift (.var 0)) (.wty A.shift.shift B.shift.shift))
        (.pi true (.pi true (.app true B.shift.shift (.var 1))
            (.app true P.shift.shift.shift (.app true (.var 1) (.var 0))))
          (.app true P.shift.shift.shift (.sup (.var 2) (.var 1))))).inst x) (G₁ x))
    (arity : InterpAt l (.app true B a) (F a)) (whole : InterpAt l (.wty A B) (treeSem SA F))
    (ga : SA.good a)
    (children : ∀ b, (F a).good b → TreeGood SA F (.app true g b)) :
    ∃ Sf H K G₃, G₁ a = piSem true Sf H ∧ Sf.good g ∧
      (∀ env body, (∀ b wb, (F a).good b → (F a).real b wb →
          Realises (.pair wb env) body (treeSem SA F) (.app true g b)) →
        Sf.real g (.clos env body)) ∧
      H g = piSem true (piSem true (F a) K) G₃ ∧
      (∀ b, (F a).good b → InterpAt l (.app true P (.app true g b)) (K b)) ∧
      (∀ r, (piSem true (F a) K).good r → InterpAt l (.app true P (.sup a g)) (G₃ r)) := by
  have at_a := family a ga
  have first : (Tm.pi true (.pi true (.app true B.shift (.var 0))
          (.wty A.shift.shift B.shift.shift))
        (.pi true (.pi true (.app true B.shift.shift (.var 1))
            (.app true P.shift.shift.shift (.app true (.var 1) (.var 0))))
          (.app true P.shift.shift.shift (.sup (.var 2) (.var 1))))).inst a =
      .pi true (.pi true (.app true B a) (.wty A.shift B.shift))
        (.pi true (.pi true (.app true B.shift a.shift)
            (.app true P.shift.shift (.app true (.var 1) (.var 0))))
          (.app true P.shift.shift (.sup a.shift.shift (.var 1)))) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_up, Tm.shift_inst]
    rfl
  rw [first] at at_a
  obtain ⟨Sf, H, domF, famH, eq₁⟩ := interp_pi at_a
  obtain ⟨SD, W, domB, famW, eqF⟩ := interp_pi domF
  have d := InterpAt.unique arity domB (Conv.refl _)
  subst d
  have target : ∀ b, (F a).good b → W b = treeSem SA F := by
    intro b gb
    have out := famW b gb
    have shape : (Tm.wty A.shift B.shift).inst b = .wty A B := by
      simp only [Tm.inst, Tm.subst, Tm.shift_inst]
    rw [shape] at out
    exact InterpAt.unique out whole (Conv.refl _)
  have gg : Sf.good g := by
    rw [eqF]
    intro b gb
    rw [target b gb]
    exact children b gb
  have at_g := famH g gg
  have second : (Tm.pi true (.pi true (.app true B.shift a.shift)
          (.app true P.shift.shift (.app true (.var 1) (.var 0))))
        (.app true P.shift.shift (.sup a.shift.shift (.var 1)))).inst g =
      .pi true (.pi true (.app true B a) (.app true P.shift (.app true g.shift (.var 0))))
        (.app true P.shift (.sup a.shift g.shift)) := by
    simp only [Tm.inst, Tm.subst, Tm.shift_subst_up, Tm.shift_inst]
    rfl
  rw [second] at at_g
  obtain ⟨Sih, G₃, domI, famG, eq₂⟩ := interp_pi at_g
  obtain ⟨SD', K, domB', famK, eqI⟩ := interp_pi domI
  have d' := InterpAt.unique arity domB' (Conv.refl _)
  subst d'
  refine ⟨Sf, H, K, G₃, eq₁, gg, fun env body test => ?_, eqI ▸ eq₂, fun b gb => ?_,
    fun r gr => ?_⟩
  · rw [eqF]
    refine ⟨env, body, rfl, fun b wb gb rb s u v run => ?_⟩
    rw [target b gb]
    exact test b wb gb rb s u v run
  · have out := famK b gb
    have shape : (Tm.app true P.shift (.app true g.shift (.var 0))).inst b =
        .app true P (.app true g b) := by
      simp only [Tm.inst, Tm.subst, Tm.shift_inst]
      rfl
    rwa [shape] at out
  · have out := famG r (eqI ▸ gr)
    have shape : (Tm.app true P.shift (.sup a.shift g.shift)).inst r =
        .app true P (.sup a g) := by
      simp only [Tm.inst, Tm.subst, Tm.shift_inst]
    rwa [shape] at out

/-- **the fundamental lemma.** -/
theorem fundamental {Γ t A} (derivation : Typed Γ t A) : Holds Γ t A := by
  induction derivation with
  | @var Γ n A found =>
      intro σ valid
      obtain ⟨i, S, interp, good⟩ := valid _ _ found
      refine ⟨i, S, interp, good, fun marks ρ erasable env s u v run => ?_⟩
      obtain ⟨w, look, real⟩ := env _ _ found erasable i S interp
      cases run with
      | var got => rw [look] at got; cases got; exact real
  | @sort Γ i =>
      intro σ _
      exact ⟨i + 2, univSem (i + 1), InterpAt.univ (by omega),
        ⟨univSem i, InterpAt.univ (by omega)⟩, fun _ _ _ _ _ _ _ _ => trivial⟩
  | @pi Γ k A B i j _ _ ihA ihB =>
      intro σ valid
      obtain ⟨SA, domain⟩ := ihA.type valid
      have family : ∀ a, SA.good a → ∃ S, InterpAt j ((B.subst σ.up).inst a) S := by
        intro a ga
        rw [Tm.subst_up_inst]
        exact ihB.type (valid.cons domain ga)
      obtain ⟨F, whole, _⟩ := pi_type (k := k) domain family
      exact ⟨max i j + 1, univSem (max i j), InterpAt.univ (by omega), ⟨_, whole⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
  | @lam Γ k A b B i j _ _ _ ihA ihB ihb =>
      intro σ valid
      obtain ⟨SA, domain⟩ := ihA.type valid
      have family : ∀ a, SA.good a → ∃ S, InterpAt j ((B.subst σ.up).inst a) S := by
        intro a ga
        rw [Tm.subst_up_inst]
        exact ihB.type (valid.cons domain ga)
      obtain ⟨F, whole, fam⟩ := pi_type (k := k) domain family
      have body : ∀ a, SA.good a →
          (F a).good (b.subst (Sub.cons a σ)) ∧
            ∀ marks ρ, Erasable marks b → Env marks (A :: Γ) (Sub.cons a σ) ρ →
              Realises ρ (erase marks b) (F a) (b.subst (Sub.cons a σ)) := by
        intro a ga
        refine ihb.at (j := j) (valid.cons domain ga) ?_
        rw [← Tm.subst_up_inst]
        exact fam a ga
      have beta : ∀ a, Conv (.app k ((Tm.lam k b).subst σ) a) (b.subst (Sub.cons a σ)) := by
        intro a
        rw [← Tm.subst_up_inst]
        exact Par.conv (.beta (Par.rfl' _) (Par.rfl' _))
      refine ⟨_, _, whole, fun a ga => ?_, fun marks ρ erasable env s u v run => ?_⟩
      · exact (InterpAt.closed (fam a ga)).good (body a ga).1 (beta a)
      · cases k with
        | true =>
            simp only [erase] at run
            cases run with
            | lam =>
              refine ⟨_, _, rfl, fun a w ga ra s' u' v' run' => ?_⟩
              have real := (body a ga).2 (true :: marks) _ erasable
                (env.kept domain ra) _ _ _ run'
              exact (InterpAt.closed (fam a ga)).real real (beta a)
        | false =>
            intro a ga
            have real := (body a ga).2 (false :: marks) ρ erasable env.dropped _ _ _ run
            exact (InterpAt.closed (fam a ga)).real real (beta a)
  | @app Γ k f a A B _ _ ihf iha =>
      intro σ valid
      obtain ⟨i, S, interp, good, real⟩ := ihf σ valid
      obtain ⟨SA, F, domain, fam, same⟩ := interp_pi interp
      subst same
      obtain ⟨argGood, argReal⟩ := iha.at valid domain
      have type : InterpAt i ((B.inst a).subst σ) (F (a.subst σ)) := by
        rw [Tm.subst_inst]; exact fam _ argGood
      refine ⟨i, _, type, good _ argGood, fun marks ρ erasable env s u v run => ?_⟩
      cases k with
      | true =>
          simp only [erase] at run
          cases run with
          | app runF runA runB =>
            obtain ⟨closed, body, e, test⟩ := real marks ρ erasable.1 env _ _ _ runF
            cases e
            exact test _ _ argGood (argReal marks ρ erasable.2 env _ _ _ runA) _ _ _ runB
      | false => exact real marks ρ erasable env _ _ _ run _ argGood
  | @letE Γ k a A b B i _ _ _ ihA iha ihb =>
      intro σ valid
      obtain ⟨SA, domain⟩ := ihA.type valid
      obtain ⟨argGood, argReal⟩ := iha.at valid domain
      obtain ⟨j, S, interp, good, real⟩ := ihb _ (valid.cons domain argGood)
      have zeta : Conv ((Tm.letE k a b).subst σ) (b.subst (Sub.cons (a.subst σ) σ)) := by
        rw [← Tm.subst_up_inst]
        exact Par.conv (.zeta (Par.rfl' _) (Par.rfl' _))
      refine ⟨j, S, by rw [Tm.inst_subst]; exact interp,
        (InterpAt.closed interp).good good zeta, fun marks ρ erasable env s u v run => ?_⟩
      refine (InterpAt.closed interp).real ?_ zeta
      cases k with
      | true =>
          simp only [erase] at run
          cases run with
          | letE runA runB =>
            exact real (true :: marks) _ erasable.2
              (env.kept domain (argReal marks ρ erasable.1 env _ _ _ runA)) _ _ _ runB
      | false => exact real (false :: marks) ρ erasable env.dropped _ _ _ run
  | bool =>
      intro σ _
      refine ⟨1, univSem 0, InterpAt.univ (by omega), ⟨boolSem, ?_⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
      rw [interpAt_eq]; exact .bool (Conv.refl _)
  | tt =>
      intro σ _
      refine ⟨0, boolSem, by rw [interpAt_eq]; exact .bool (Conv.refl _),
        .inl (Conv.refl _), fun _ _ _ _ s u v run => ?_⟩
      cases run with
      | con fields => cases fields; exact .inl ⟨Conv.refl _, rfl⟩
  | ff =>
      intro σ _
      refine ⟨0, boolSem, by rw [interpAt_eq]; exact .bool (Conv.refl _),
        .inr (Conv.refl _), fun _ _ _ _ s u v run => ?_⟩
      cases run with
      | con fields => cases fields; exact .inr ⟨Conv.refl _, rfl⟩
  | @boolElim Γ P t f b i _ _ _ _ ihP iht ihf ihb =>
      intro σ valid
      have boolType : InterpAt 0 (Tm.bool.subst σ) boolSem := by
        rw [interpAt_eq]; exact .bool (Conv.refl _)
      have motive := family_type ihP valid boolType
      obtain ⟨bGood, bReal⟩ := ihb.at valid boolType
      obtain ⟨S, type⟩ := motive _ bGood
      have branch : ∀ c : Tm, Conv (b.subst σ) c →
          Conv ((Tm.boolElim P t f b).subst σ)
              (.boolElim (P.subst σ) (t.subst σ) (f.subst σ) c) ∧
            InterpAt i (.app true (P.subst σ) c) S := by
        intro c same
        refine ⟨same.map (f := fun x => .boolElim (P.subst σ) (t.subst σ) (f.subst σ) x)
          fun step => .boolElim (Par.rfl' _) (Par.rfl' _) (Par.rfl' _) step, ?_⟩
        exact type.conv (Conv.app (Conv.refl _) same.symm)
      have whenTrue : Conv (b.subst σ) .tt →
          S.good ((Tm.boolElim P t f b).subst σ) ∧
            ∀ marks ρ, Erasable marks t → Env marks Γ σ ρ → ∀ s u v,
              Eval machine ρ (erase marks t) s u v →
                S.real ((Tm.boolElim P t f b).subst σ) v := by
        intro same
        obtain ⟨step, typeAt⟩ := branch _ same
        have all := step.trans (Par.conv (.boolTrue (Par.rfl' _)))
        obtain ⟨good, real⟩ := iht.at valid typeAt
        exact ⟨(InterpAt.closed type).good good all, fun marks ρ e env s u v run =>
          (InterpAt.closed type).real (real marks ρ e env _ _ _ run) all⟩
      have whenFalse : Conv (b.subst σ) .ff →
          S.good ((Tm.boolElim P t f b).subst σ) ∧
            ∀ marks ρ, Erasable marks f → Env marks Γ σ ρ → ∀ s u v,
              Eval machine ρ (erase marks f) s u v →
                S.real ((Tm.boolElim P t f b).subst σ) v := by
        intro same
        obtain ⟨step, typeAt⟩ := branch _ same
        have all := step.trans (Par.conv (.boolFalse (Par.rfl' _)))
        obtain ⟨good, real⟩ := ihf.at valid typeAt
        exact ⟨(InterpAt.closed type).good good all, fun marks ρ e env s u v run =>
          (InterpAt.closed type).real (real marks ρ e env _ _ _ run) all⟩
      refine ⟨i, S, type, bGood.elim (fun h => (whenTrue h).1) (fun h => (whenFalse h).1),
        fun marks ρ erasable env s u v run => ?_⟩
      simp only [erase] at run
      cases run with
      | caseCon scrutinee chosen rest =>
          have value := bReal marks ρ erasable.2.2 env _ _ _ scrutinee
          rcases value with ⟨same, shape⟩ | ⟨same, shape⟩ <;> cases shape <;>
            cases chosen
          · exact (whenTrue same).2 marks ρ erasable.1 env _ _ _ rest
          · exact (whenFalse same).2 marks ρ erasable.2.1 env _ _ _ rest
      | caseLit scrutinee _ _ =>
          have value := bReal marks ρ erasable.2.2 env _ _ _ scrutinee
          rcases value with ⟨_, shape⟩ | ⟨_, shape⟩ <;> cases shape
  | nat =>
      intro σ _
      refine ⟨1, univSem 0, InterpAt.univ (by omega), ⟨natSem, ?_⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
      rw [interpAt_eq]; exact .nat (Conv.refl _)
  | zero =>
      intro σ _
      refine ⟨0, natSem, by rw [interpAt_eq]; exact .nat (Conv.refl _),
        NatGood.zero (Conv.refl _), fun _ _ _ _ s u v run => ?_⟩
      cases run with
      | con fields => cases fields; exact NatReal.zero (Conv.refl _)
  | @succ Γ n _ ih =>
      intro σ valid
      have type : InterpAt 0 (Tm.nat.subst σ) natSem := by
        rw [interpAt_eq]; exact .nat (Conv.refl _)
      obtain ⟨good, real⟩ := ih.at valid type
      refine ⟨0, natSem, type, NatGood.succ (Conv.refl _) good,
        fun marks ρ erasable env s u v run => ?_⟩
      simp only [erase] at run
      cases run with
      | con fields =>
          cases fields with
          | pair head tail =>
              cases tail
              exact NatReal.succ (Conv.refl _) (real marks ρ erasable env _ _ _ head)
  | @natElim Γ P z s n i _ _ _ _ ihP ihz ihs ihn =>
      intro σ valid
      have natType : InterpAt 0 (Tm.nat.subst σ) natSem := by
        rw [interpAt_eq]; exact .nat (Conv.refl _)
      have motive := family_type ihP valid natType
      obtain ⟨nGood, nReal⟩ := ihn.at valid natType
      obtain ⟨S, type⟩ := motive _ nGood
      obtain ⟨zType, zTypeAt⟩ := motive (.zero) (NatGood.zero (Conv.refl _))
      obtain ⟨zGood, zReal⟩ := ihz.at valid zTypeAt
      obtain ⟨l, Ss, sType, sGood, sReal⟩ := ihs σ valid
      rw [succType_subst] at sType
      obtain ⟨SN, G, domain, family, same⟩ := interp_pi sType
      subst same
      have dom : SN = natSem := (InterpAt.unique natType domain (Conv.refl _)).symm
      have scrut : ∀ a c, Conv a c → Conv
          (.natElim (P.subst σ) (z.subst σ) (s.subst σ) a)
          (.natElim (P.subst σ) (z.subst σ) (s.subst σ) c) := fun a c same =>
        same.map (f := fun x => .natElim (P.subst σ) (z.subst σ) (s.subst σ) x)
          fun step => .natElim (Par.rfl' _) (Par.rfl' _) (Par.rfl' _) step
      have method := fun m (gm : NatGood m) Sm (typeM : InterpAt i (.app true (P.subst σ) m) Sm) =>
        succ_method (P := P.subst σ) domain family dom gm typeM
      have goods : ∀ m, NatGood m → ∀ Sm, InterpAt i (.app true (P.subst σ) m) Sm →
          Sm.good (.natElim (P.subst σ) (z.subst σ) (s.subst σ) m) := by
        intro m gm
        induction gm with
        | @zero a c =>
            intro Sm typeM
            have back := typeM.conv (Conv.app (Conv.refl _) c.symm)
            have eq := InterpAt.unique zTypeAt back (Conv.refl _)
            subst eq
            exact (InterpAt.closed typeM).good zGood
              ((scrut _ _ c).trans (Par.conv (.natZero (Par.rfl' _))))
        | @succ a p c gp ih =>
            intro Sm typeM
            obtain ⟨Sp, typeP⟩ := motive _ gp
            obtain ⟨H, eq, result⟩ := method p gp Sp typeP
            have prev := ih Sp typeP
            have step := sGood p (dom ▸ gp)
            rw [eq] at step
            have out := step _ prev
            have back := typeM.conv (Conv.app (Conv.refl _) c.symm)
            have same := InterpAt.unique (result _ prev) back (Conv.refl _)
            rw [same] at out
            exact (InterpAt.closed typeM).good out
              ((scrut _ _ c).trans (Par.conv (.natSucc (Par.rfl' _) (Par.rfl' _)
                (Par.rfl' _) (Par.rfl' _))))
      refine ⟨i, S, type, goods _ nGood S type, fun marks ρ erasable env st u v run => ?_⟩
      simp only [erase] at run
      obtain ⟨vz, vs, vn, ⟨_, _, runZ⟩, ⟨_, _, runS⟩, ⟨_, _, runN⟩, _, _, runCase⟩ :=
        natrec_run run
      have realZ := zReal marks ρ erasable.1 env _ _ _ runZ
      have realS := sReal marks ρ erasable.2.1 env _ _ _ runS
      have realN := nReal marks ρ erasable.2.2 env _ _ _ runN
      have loop : ∀ m vm, NatReal m vm → ∀ a b r,
          Eval machine (.pair vm (.pair vs (.pair vz .nil))) natCase a b r →
          ∀ Sm, InterpAt i (.app true (P.subst σ) m) Sm →
            Sm.real (.natElim (P.subst σ) (z.subst σ) (s.subst σ) m) r := by
        intro m vm rm
        induction rm with
        | @zero a c =>
            intro _ _ r run Sm typeM
            cases run with
            | caseCon scrutinee chosen rest =>
                cases scrutinee with
                | var look =>
                    cases look
                    cases chosen
                    cases rest with
                    | var look =>
                        cases look
                        have back := typeM.conv (Conv.app (Conv.refl _) c.symm)
                        have eq := InterpAt.unique zTypeAt back (Conv.refl _)
                        subst eq
                        exact (InterpAt.closed typeM).real realZ
                          ((scrut _ _ c).trans (Par.conv (.natZero (Par.rfl' _))))
            | caseLit scrutinee _ _ =>
                cases scrutinee with
                | var look => cases look
        | @succ a p vp c rp ih =>
            intro _ _ r run Sm typeM
            cases run with
            | caseCon scrutinee chosen rest =>
                cases scrutinee with
                | var look =>
                    cases look
                    cases chosen
                    cases rest with
                    | app outer inner body =>
                      cases outer with
                      | app fn arg first =>
                        cases fn with
                        | var lookS =>
                          cases lookS
                          cases arg with
                          | var lookP =>
                            cases lookP
                            obtain ⟨_, _, _, ⟨_, _, rz⟩, ⟨_, _, rs⟩, ⟨_, _, rn⟩, _, _, rc⟩ :=
                              natrec_run inner
                            cases rz with
                            | var lz =>
                              cases lz
                              cases rs with
                              | var ls =>
                                cases ls
                                cases rn with
                                | var ln =>
                                  cases ln
                                  have gp := rp.good
                                  obtain ⟨Sp, typeP⟩ := motive _ gp
                                  obtain ⟨H, eq, result⟩ := method p gp Sp typeP
                                  have prevReal := ih _ _ _ rc Sp typeP
                                  have prevGood := goods p gp Sp typeP
                                  obtain ⟨_, _, e₁, test₁⟩ := realS
                                  cases e₁
                                  have r₁ := test₁ p _ (dom ▸ gp) (dom ▸ rp) _ _ _ first
                                  rw [eq] at r₁
                                  obtain ⟨_, _, e₂, test₂⟩ := r₁
                                  cases e₂
                                  have out := test₂ _ _ prevGood prevReal _ _ _ body
                                  have back := typeM.conv (Conv.app (Conv.refl _) c.symm)
                                  have same := InterpAt.unique (result _ prevGood) back
                                    (Conv.refl _)
                                  rw [same] at out
                                  exact (InterpAt.closed typeM).real out
                                    ((scrut _ _ c).trans (Par.conv (.natSucc (Par.rfl' _)
                                      (Par.rfl' _) (Par.rfl' _) (Par.rfl' _))))
            | caseLit scrutinee _ _ =>
                cases scrutinee with
                | var look => cases look
      exact loop _ _ realN _ _ _ runCase S type
  | void =>
      intro σ _
      refine ⟨1, univSem 0, InterpAt.univ (by omega), ⟨voidSem, ?_⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
      rw [interpAt_eq]; exact .void (Conv.refl _)
  | @abort Γ e A i _ _ ihe _ =>
      intro σ valid
      have type : InterpAt 0 (Tm.void.subst σ) voidSem := by
        rw [interpAt_eq]; exact .void (Conv.refl _)
      exact ((ihe.at valid type).1).elim
  | @id Γ A x y i _ _ _ _ _ _ =>
      intro σ _
      refine ⟨i + 1, univSem i, InterpAt.univ (by omega), ⟨idSem (x.subst σ) (y.subst σ), ?_⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
      rw [interpAt_eq]; exact .id (Conv.refl _)
  | @refl Γ x A i _ _ _ _ =>
      intro σ _
      refine ⟨0, idSem (x.subst σ) (x.subst σ),
        by rw [interpAt_eq]; exact .id (Conv.refl _), ⟨Conv.refl _, Conv.refl _⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
  | @jElim Γ P d q A x y i j _ _ _ _ _ _ _ _ _ ihq _ ihd =>
      intro σ valid
      have idType : InterpAt 0 ((Tm.id A x y).subst σ) (idSem (x.subst σ) (y.subst σ)) := by
        rw [interpAt_eq]; exact .id (Conv.refl _)
      obtain ⟨⟨ends, proof⟩, _⟩ := ihq.at valid idType
      obtain ⟨l, S, type, good, real⟩ := ihd σ valid
      have moved : InterpAt l ((Tm.app true (.app true P y) q).subst σ) S :=
        type.conv (Conv.app (Conv.app (Conv.refl _) ends.symm) proof)
      have contract : Conv ((Tm.jElim P d q).subst σ) (d.subst σ) :=
        (proof.map (f := fun w => .jElim (P.subst σ) (d.subst σ) w)
          fun step => .jElim (Par.rfl' _) (Par.rfl' _) step).trans
            (Par.conv (.jRefl (Par.rfl' _)))
      refine ⟨l, S, moved, (InterpAt.closed type).good good contract,
        fun marks ρ erasable env s u v run => ?_⟩
      simp only [erase] at run
      cases run with
      | jay base =>
          exact (InterpAt.closed type).real (real marks ρ erasable env _ _ _ base) contract
  | @wty Γ A B i j _ _ ihA ihB =>
      intro σ valid
      obtain ⟨SA, domain⟩ := ihA.type valid
      obtain ⟨F, whole, _⟩ := tree_type domain
        (family_type ihB valid domain)
      exact ⟨max i j + 1, univSem (max i j), InterpAt.univ (by omega), ⟨_, whole⟩,
        fun _ _ _ _ _ _ _ _ => trivial⟩
  | @sup Γ A B a f i j _ _ _ _ ihA ihB iha ihf =>
      intro σ valid
      obtain ⟨SA, domain⟩ := ihA.type valid
      obtain ⟨F, whole, fam⟩ := tree_type domain
        (family_type ihB valid domain)
      obtain ⟨aGood, aReal⟩ := iha.at valid domain
      obtain ⟨l, Sf, fType, fGood, fReal⟩ := ihf σ valid
      simp only [Tm.subst, Tm.shift_subst_up] at fType
      obtain ⟨SD, H, dom, codomain, same⟩ := interp_pi fType
      subst same
      have d := InterpAt.unique (fam _ aGood) dom (Conv.refl _)
      subst d
      have child : ∀ b, (F (a.subst σ)).good b → H b = treeSem SA F := by
        intro b gb
        have out := codomain b gb
        have shape : (Tm.wty (A.subst σ).shift (B.subst σ).shift).inst b =
            .wty (A.subst σ) (B.subst σ) := by
          simp only [Tm.inst, Tm.subst, Tm.shift_inst]
        rw [shape] at out
        exact InterpAt.unique out whole (Conv.refl _)
      have children : ∀ b, (F (a.subst σ)).good b →
          TreeGood SA F (.app true (f.subst σ) b) := by
        intro b gb
        have out := fGood b gb
        rw [child b gb] at out
        exact out
      refine ⟨_, _, whole, .sup (Conv.refl _) aGood children,
        fun marks ρ erasable env s u v run => ?_⟩
      simp only [erase] at run
      cases run with
      | con fields =>
          cases fields with
          | pair head tail =>
            cases tail with
            | pair second rest =>
              cases rest
              obtain ⟨_, _, e, test⟩ := fReal marks ρ erasable.2 env _ _ _ second
              cases e
              refine .sup (Conv.refl _) aGood (aReal marks ρ erasable.1 env _ _ _ head)
                children fun b wb gb rb s' u' v' run' => ?_
              have out := test b wb gb rb _ _ _ run'
              rw [child b gb] at out
              exact out
  | @wElim Γ A B P s w i j l _ _ _ _ _ ihA ihB ihP ihs ihw =>
      intro σ valid
      obtain ⟨SA, domain⟩ := ihA.type valid
      obtain ⟨F, whole, fam⟩ := tree_type domain
        (family_type ihB valid domain)
      have motive := family_type (A := .wty A B) ihP valid whole
      obtain ⟨wGood, wReal⟩ := ihw.at valid whole
      obtain ⟨S, type⟩ := motive _ wGood
      obtain ⟨ls, Ss, sType, sGood, sReal⟩ := ihs σ valid
      rw [stepType_subst] at sType
      obtain ⟨SD, G₁, dom, family, same⟩ := interp_pi sType
      subst same
      have d := InterpAt.unique domain dom (Conv.refl _)
      subst d
      have scrut : ∀ a c, Conv a c → Conv (.wElim (P.subst σ) (s.subst σ) a)
          (.wElim (P.subst σ) (s.subst σ) c) := fun a c same =>
        same.map (f := fun x => .wElim (P.subst σ) (s.subst σ) x)
          fun step => .wElim (Par.rfl' _) (Par.rfl' _) step
      have level : ∀ {X T}, InterpAt ls X T → InterpAt (max ls (max i j)) X T :=
        fun h => h.lift (Nat.le_max_left _ _)
      have step := fun a g (ga : SA.good a)
          (children : ∀ b, (F a).good b → TreeGood SA F (.app true g b)) =>
        tree_step (l := max ls (max i j)) (P := P.subst σ) (A := A.subst σ) (B := B.subst σ)
          (fun x gx => level (family x gx))
          ((fam a ga).lift (Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_right _ _)))
          (whole.lift (Nat.le_max_right _ _)) ga children
      have beta : ∀ g b, Conv
          (.app true (recursive (P.subst σ) (s.subst σ) g) b)
          (.wElim (P.subst σ) (s.subst σ) (.app true g b)) := by
        intro g b
        have one : Par (.app true (recursive (P.subst σ) (s.subst σ) g) b)
            ((Tm.wElim (P.subst σ).shift (s.subst σ).shift (.app true g.shift (.var 0))).inst b) :=
          .beta (Par.rfl' _) (Par.rfl' _)
        have shape : (Tm.wElim (P.subst σ).shift (s.subst σ).shift
              (.app true g.shift (.var 0))).inst b =
            .wElim (P.subst σ) (s.subst σ) (.app true g b) := by
          simp only [Tm.inst, Tm.subst, Tm.shift_inst]
          rfl
        rw [shape] at one
        exact one.conv
      have compute : ∀ w a g, Conv w (.sup a g) → Conv
          (.wElim (P.subst σ) (s.subst σ) w)
          (.app true (.app true (.app true (s.subst σ) a) g)
            (recursive (P.subst σ) (s.subst σ) g)) := fun w a g c =>
        (scrut _ _ c).trans (Par.conv (.wSup (Par.rfl' _) (Par.rfl' _) (Par.rfl' _)
          (Par.rfl' _)))
      have goods : ∀ w, TreeGood SA F w → ∀ Sm, InterpAt l (.app true (P.subst σ) w) Sm →
          Sm.good (.wElim (P.subst σ) (s.subst σ) w) := by
        intro w tree
        induction tree with
        | @sup w a g c ga children ih =>
            intro Sm typeW
            obtain ⟨Sf, H, K, G₃, eq₁, gg, _, eq₂, kids, result⟩ := step a g ga children
            have recur : (piSem true (F a) K).good (recursive (P.subst σ) (s.subst σ) g) := by
              intro b gb
              obtain ⟨Sc, typeC⟩ := motive _ (children b gb)
              have eq := InterpAt.unique (kids b gb) typeC (Conv.refl _)
              subst eq
              exact (InterpAt.closed typeC).good (ih b gb _ typeC) (beta g b)
            have first := sGood a ga
            rw [eq₁] at first
            have second := first g gg
            rw [eq₂] at second
            have third := second _ recur
            have back := typeW.conv (Conv.app (Conv.refl _) c.symm)
            have same := InterpAt.unique (result _ recur) back (Conv.refl _)
            rw [same] at third
            exact (InterpAt.closed typeW).good third (compute w a g c)
      refine ⟨l, S, type, goods _ wGood S type, fun marks ρ erasable env st u v run => ?_⟩
      simp only [erase] at run
      obtain ⟨vs, vw, ⟨_, _, runS⟩, ⟨_, _, runW⟩, _, _, runCase⟩ := wrec_run run
      have realS := sReal marks ρ erasable.1 env _ _ _ runS
      have realW := wReal marks ρ erasable.2 env _ _ _ runW
      have loop : ∀ w vw, TreeReal SA F w vw → ∀ a b r,
          Eval machine (.pair vw (.pair vs .nil)) treeCase a b r →
          ∀ Sm, InterpAt l (.app true (P.subst σ) w) Sm →
            Sm.real (.wElim (P.subst σ) (s.subst σ) w) r := by
        intro w vw tree
        induction tree with
        | @sup w a g va kenv kbody c ga ra children runs ih =>
            intro _ _ r run Sm typeW
            obtain ⟨Sf, H, K, G₃, eq₁, gg, gReal, eq₂, kids, result⟩ := step a g ga children
            have fReal : Sf.real g (.clos kenv kbody) := gReal kenv kbody
              fun b wb gb rb s' u' v' run' => runs b wb gb rb s' u' v' run'
            have recur : (piSem true (F a) K).good (recursive (P.subst σ) (s.subst σ) g) := by
              intro b gb
              obtain ⟨Sc, typeC⟩ := motive _ (children b gb)
              have eq := InterpAt.unique (kids b gb) typeC (Conv.refl _)
              subst eq
              exact (InterpAt.closed typeC).good (goods _ (children b gb) _ typeC) (beta g b)
            have recReal : (piSem true (F a) K).real
                (recursive (P.subst σ) (s.subst σ) g)
                (.clos (.pair va (.pair (.clos kenv kbody)
                    (.pair (.con 0 (.pair va (.pair (.clos kenv kbody) .nil)))
                      (.pair vs .nil))))
                  (.app (.app (.glob (.total 1)) (.var 4))
                    (.app (.var 2) (.var 0)))) := by
              refine ⟨_, _, rfl, fun b wb gb rb s' u' v' run' => ?_⟩
              obtain ⟨_, _, ⟨_, _, rs⟩, ⟨_, _, rw'⟩, _, _, rc⟩ :=
                wrec_run run'
              cases rs with
              | var ls' =>
                cases ls'
                cases rw' with
                | app fk ak bk =>
                  cases fk with
                  | var lk =>
                    cases lk
                    cases ak with
                    | var lb =>
                      cases lb
                      obtain ⟨Sc, typeC⟩ := motive _ (children b gb)
                      have eq := InterpAt.unique (kids b gb) typeC (Conv.refl _)
                      subst eq
                      exact (InterpAt.closed typeC).real
                        (ih b _ gb rb _ _ _ bk _ _ _ rc _ typeC) (beta g b)
            cases run with
            | caseLit scrutinee _ _ =>
                cases scrutinee with
                | var look => cases look
            | caseCon scrutinee chosen rest =>
              cases scrutinee with
              | var look =>
                cases look
                cases chosen
                cases rest with
                | app outer inner body =>
                  cases inner with
                  | lam =>
                    cases outer with
                    | app middle second body₂ =>
                      cases middle with
                      | app fn first body₁ =>
                        cases fn with
                        | var lookS =>
                          cases lookS
                          cases first with
                          | var lookA =>
                            cases lookA
                            cases second with
                            | var lookG =>
                              cases lookG
                              obtain ⟨_, _, e₀, test₀⟩ := realS
                              cases e₀
                              have r₁ := test₀ a va ga ra _ _ _ body₁
                              rw [eq₁] at r₁
                              obtain ⟨_, _, e₁, test₁⟩ := r₁
                              cases e₁
                              have r₂ := test₁ g _ gg fReal _ _ _ body₂
                              rw [eq₂] at r₂
                              obtain ⟨_, _, e₂, test₂⟩ := r₂
                              cases e₂
                              have out := test₂ _ _ recur recReal _ _ _ body
                              have back := typeW.conv (Conv.app (Conv.refl _) c.symm)
                              have same := InterpAt.unique (result _ recur) back (Conv.refl _)
                              rw [same] at out
                              exact (InterpAt.closed typeW).real out (compute w a g c)
      exact loop _ _ realW _ _ _ runCase S type
  | @conv Γ t A B i _ same _ ih ihB =>
      intro σ valid
      obtain ⟨j, S, type, good, real⟩ := ih σ valid
      obtain ⟨T, typeB⟩ := ihB.type valid
      have eq := InterpAt.unique type typeB (same.subst σ)
      subst eq
      exact ⟨i, S, typeB, good, real⟩

end LambdaP.Pure
