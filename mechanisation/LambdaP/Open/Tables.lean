/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Open.Elimination

/-!
# calls of partial tables

two calls of a table at related arguments either compute to one entry, or both are blocked. the
argument tree of an entry is typed in the prefix of the table. a term which evaluates to a tree with
the same shape is related to it, whatever the spelling of its parameters.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {V : Signature} {S : Place} {F : Family} {f j o : Nat} {M : Member} {C : Ctor} {p : Primitive}
  {q x y t u A : Tm} {key : Skeleton} {before rest : List Arg}

/-- evaluation to a tree with a literal at its root. -/
theorem deep_lit {n : Nat} (h : Red S .deep x t) (k : t.skeleton = some (.lit n)) :
    Steps S x (.lit n) := by
  generalize e : Mode.deep = m at h
  induction h <;> cases e
  case deepStep s _ _ ih => exact .step s (ih k rfl)
  case deepLit => cases k; exact .refl _
  case deepCon => simp [Tm.skeleton] at k
  case deepNil => simp [Tm.skeleton] at k
  case deepCons h' _ t' _ _ _ _ =>
    cases a : h'.skeleton <;> cases b : t'.skeleton <;> simp [Tm.skeleton, a, b] at k

/-- evaluation to a tree with a constructor at its root. -/
theorem deep_con {c : Nat} {k : Skeleton} (h : Red S .deep x t)
    (e : t.skeleton = some (.con f j c k)) :
    ∃ q a s, Steps S x (.con f j c q a) ∧ Red S .deep a s ∧ s.skeleton = some k := by
  generalize m : Mode.deep = mode at h
  induction h <;> cases m
  case deepStep s _ _ ih =>
    obtain ⟨q, a, b, r, d⟩ := ih e rfl
    exact ⟨q, a, b, .step s r, d⟩
  case deepLit => cases e
  case deepCon d _ =>
    simp only [Tm.skeleton, Option.map_eq_some_iff, Skeleton.con.injEq] at e
    obtain ⟨_, k, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, .refl _, d, k⟩
  case deepNil => cases e
  case deepCons h' _ t' _ _ _ _ =>
    cases a : h'.skeleton <;> cases b : t'.skeleton <;> simp [Tm.skeleton, a, b] at e

/-- evaluation of a tuple evaluates its members. -/
theorem deep_cons {s : Tm} (h : Red S .deep (.cons x s) t) (e : t.skeleton = some key) :
    ∃ x' s' k l, Red S .deep x x' ∧ Red S .deep s s' ∧ x'.skeleton = some k ∧
      s'.skeleton = some l ∧ key = .cons k l := by
  cases h with
  | deepStep r _ => exact (Red.value S r rfl trivial).elim
  | @deepCons _ h' _ t' a b =>
    cases k : h'.skeleton <;> cases l : t'.skeleton <;> simp [Tm.skeleton, k, l] at e
    exact ⟨_, _, _, _, a, b, k, l, e.symm⟩

/-- the key of a tuple is a pair of keys. -/
theorem key_cons {s : Tm} (e : (Tm.cons x s).skeleton = some key) :
    ∃ k l, x.skeleton = some k ∧ s.skeleton = some l ∧ key = .cons k l := by
  cases k : x.skeleton <;> cases l : s.skeleton <;> simp [Tm.skeleton, k, l] at e
  exact ⟨_, _, rfl, rfl, e.symm⟩

/-- a tree is related to every term which evaluates to its shape, and evaluation respects the
relation there. no tree has the type of a function. -/
def ReadsAt (S : Place) (A u : Tm) : Prop :=
  Related S A u u ∧ ∀ key, u.skeleton = some key →
    (∀ k D E, (meaningOf S A).head ≠ .pi k D E) ∧
    ∀ {x y t}, Related S A x y → Red S .deep x t → t.skeleton = some key →
      Related S A u x ∧ ∃ t', Red S .deep y t' ∧ t'.skeleton = some key

/-- every member of a tuple has the reading property at its own base. -/
inductive Reads (S : Place) : List Entry → Sub → Tm → Prop where
  | nil {b} : Reads S [] b .nil
  | cons {e es b x s} : ReadsAt S (e.type.subst b) x →
      Reads S es (if e.binds then Sub.cons x b else b) s → Reads S (e :: es) b (.cons x s)

/-- a direct recursive field is related at the type of the member. -/
theorem Presentation.direct {k : Bool} {ix : Tm} {l r b : Sub} {s s' : Tm}
    (d : Presentation S f F) (params : Parameters S F q)
    (m : M ∈ F.members) (c : C ∈ M.ctors)
    (shape : C.args = before ++ .recursive k [] j ix :: rest)
    (loc : Locals S F q q (before.filterMap Arg.ordinary?) l r)
    (rel : DataRel S (meaningOf S) f F q
      (.fields (.recursive k [] j ix :: rest) r b (.cons x s) (.cons y s'))) :
    Related S (((Arg.recursive k [] j ix).type f F.params.length (ordinals before)).subst l) x y := by
  obtain ⟨N, mem⟩ := d.target m c shape
  have use := IndexUse.child m c shape mem
  rw [List.map_nil, List.append_nil] at use
  have inds := d.indices use loc.symm.env loc.right
  have types := d.related mem params inds
  have sem := d.meaning mem params inds.self
  rw [show ordinals before = (before.filterMap Arg.ordinary?).length from rfl, loc.left.child]
  have direct (σ : Sub) : childType f q [] j ix σ = .data f j q (ix.subst σ) := by
    simp only [childType, substTele, pis, List.length_nil, Nat.add_zero, Tm.rename_id, Sub.upN]
  rw [direct]
  cases rel with
  | recursive child typed =>
    rw [direct] at typed
    exact (CheckedPair.related ⟨typed.1, typed.2.1, typed.2.2.1⟩ sem
      (child _ _ _ _ .nil)).convert types

/-- **related fields which evaluate to the shape of a tree of the prefix are related to it.** -/
theorem Reads.fields (d : Presentation S f F) (params : Parameters S F q)
    (m : M ∈ F.members) (c : C ∈ M.ctors) (rest : List Arg) :
    ∀ {before : List Arg} {l r b : Sub} {a a' t u : Tm} {key : Skeleton},
    C.args = before ++ rest →
    Locals S F q q (before.filterMap Arg.ordinary?) l r →
    Reads S (entries f F.params.length (ordinals before) rest) l u → u.skeleton = some key →
    DataRel S (meaningOf S) f F q (.fields rest r b a a') →
    Red S .deep a t → t.skeleton = some key →
    SpineAt S (entries f F.params.length (ordinals before) rest) l u u a ∧
      ∃ t', Red S .deep a' t' ∧ t'.skeleton = some key := by
  induction rest with
  | nil =>
    intro before l r b a a' t u key _ _ reads k rel _ _
    cases reads
    cases rel
    cases k
    exact ⟨.nil, _, .deepNil, rfl⟩
  | cons arg rest ih =>
    intro before l r b a a' t u key shape loc reads k rel deep kt
    have next : C.args = (before ++ [arg]) ++ rest := by simp [shape]
    cases reads with
    | @cons _ _ _ u₀ us head tail =>
      obtain ⟨k₀, k₁, e₀, e₁, rfl⟩ := key_cons k
      obtain ⟨self, read⟩ := head
      obtain ⟨notPi, read⟩ := read _ e₀
      cases rel with
      | @ordinary k T _ _ _ x y s s' e rel =>
        obtain ⟨x', s₁, _, _, dx, ds, kx, ks, same⟩ := deep_cons deep kt
        cases same
        have form : Linked S ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse)
          (.sort (d.level _ T)) T T := (d.types _ _ (.ordinary m c shape)).2
        have change := form loc.symm.env.left loc.symm.env
        have pair : Related S (T.subst l) x y :=
          Related.convert ⟨_, _, change.meanings.1, e⟩ change
        obtain ⟨link, y', dy, ky⟩ := read pair dx kx
        have out := ih next (loc.extend d m c shape link)
          (by rw [ordinals_snoc]; exact tail) e₁ rel ds ks
        rw [ordinals_snoc] at out
        obtain ⟨spine, t', dt, kt'⟩ := out
        exact ⟨.cons self link spine, _, .deepCons dy dt, by simp [Tm.skeleton, ky, kt']⟩
      | @recursive k ds j ix _ _ _ x y s s' child typed rel =>
        obtain ⟨x', s₁, _, _, dx, dt, kx, ks, same⟩ := deep_cons deep kt
        cases same
        cases ds with
        | cons D ds =>
          obtain ⟨mark, D⟩ := D
          exfalso
          obtain ⟨_, _, sem, _⟩ := self
          have head := Meaning.pi_head (B := D.subst l) (C := (pis ds (.data f j
            (varSpine F.params.length (ordinals before + (ds.length + 1))) ix)).subst l.up) sem
          rw [← sem.chosen] at head
          exact notPi _ _ _ head
        | nil =>
          have pair := d.direct params m c shape loc (.recursive child typed rel)
          obtain ⟨link, y', dy, ky⟩ := read pair dx kx
          have out := ih next loc.recursive
            (by rw [ordinals_snoc]; exact tail) e₁ rel dt ks
          rw [ordinals_snoc] at out
          obtain ⟨spine, t', dt', kt'⟩ := out
          exact ⟨.cons self link spine, _, .deepCons dy dt', by simp [Tm.skeleton, ky, kt']⟩

/-- use the interpretation of a prefix on a closed typed term. -/
theorem Interprets.closedTerm (model : Interprets V S) (d : Judg V [] (.typed x A)) : Related S A x x :=
  Linked.closed (model d)

/-- use the interpretation of a prefix on a closed equality. -/
theorem Interprets.closedEqual (model : Interprets V S) (d : Judg V [] (.equal x y A)) : Related S A x y :=
  Linked.closed (model d)

/-- use the interpretation of a prefix on a closed spine. -/
theorem Interprets.closedFields {es b} (model : Interprets V S)
    (d : Judg V [] (.fields x es b)) : SpineAt S es b x x x := by
  have h : LinkedFields S [] es b x x := model d
  have out := h (ρ := Tm.var) (σ := Tm.var) (τ := Tm.var) .nil .nil
  simpa only [Tm.subst_var] using out

/-- what typing in the prefix gives for each form. -/
def Reading (S : Place) : Form → Prop
  | .typed u A => ReadsAt S A u
  | .fields a es b => Reads S es b a
  | _ => True

/-- **trees typed in the prefix have the reading property.** -/
theorem _root_.LambdaP.Full.Judg.reading {Γ : Ctx} {J : Form} (d : Judg V Γ J)
    (sigV : CheckedTables V) (sig : Ground S) (ext : Extends V S) (model : Interprets V S)
    (pres : ∀ {f F}, V.families f = some F → Nonempty (Presentation S f F)) :
    Γ = [] → Reading S J := by
  induction d <;> intro ctx <;> subst_vars <;> simp only [Reading] <;> try trivial
  case nil => exact .nil
  case cons _ _ head tail => exact .cons (head rfl) (tail rfl)
  case lit =>
    refine ⟨model.closedTerm .lit, fun key e => ⟨?_, ?_⟩⟩
    · intro k D E; rw [(lit_meaning S).chosen]; intro h; cases h
    · intro x y t rel dx kt
      cases e
      have s := deep_lit dx kt
      rcases rel.literal with ⟨b, _⟩ | ⟨n, l, sx, sy⟩
      · exact (b.no_value s trivial).elim
      · cases Steps.unique S s (v := .lit n) trivial trivial sx
        exact ⟨l.symm, _, sy.deep .deepLit, rfl⟩
  case con f F j M c C p a found mem ctor params args form _ fields _ =>
    obtain ⟨d⟩ := pres found
    have ps := model.closedFields params
    have as_ := model.closedFields args
    have inds := model.closedFields ((sigV.family found).result_fields mem ctor params args)
    have meaning := d.meaning mem ps inds
    have m := List.mem_of_getElem? mem
    have t := List.mem_of_getElem? ctor
    have self := model.closedTerm (.con found mem ctor params args form)
    refine ⟨self, fun key e => ⟨?_, ?_⟩⟩
    · intro k D E; rw [meaning.chosen]; intro h; cases h
    intro x y w rel dx kt
    simp only [Tm.skeleton, Option.map_eq_some_iff] at e
    obtain ⟨k, ka, rfl⟩ := e
    obtain ⟨q, a₀, s, sx, ds, ks⟩ := deep_con dx kt
    have node : DataRel S (meaningOf S) f F p (.value j (resultIndices f F C p a) x y) :=
      (rel.atMeaning meaning).2.2.2
    cases node with
    | blocked b _ => exact (b.no_value sx trivial).elim
    | value mem' ctor' ep eq rx ry fs one _ =>
      have same := Steps.unique S sx (v := .con ..) trivial trivial rx.1
      cases same
      rw [mem] at mem'; cases mem'
      rw [ctor] at ctor'; cases ctor'
      obtain ⟨spine, w', dw, kw⟩ := Reads.fields (before := []) d ps m t C.args rfl (d.locals ps)
        (fields rfl) ka fs ds ks
      have nodes := (d.fields (before := []) ps ⟨M, m, C, t, rfl⟩ (d.locals ps) spine).1
      have eq := Judg.conCong (ext.families found) mem ctor ep spine.second
        (model.closedTerm form).checked.left
      have pair := CheckedPair.ofEq sig (.trans eq (.symm rx.2.2))
      refine ⟨pair.related meaning (.value mem ctor ps.second ep (.refl pair.left) rx nodes
        ⟨_, _, inds.tele _⟩ one), _, ry.1.deep (.deepCon dw), ?_⟩
      simp [Tm.skeleton, kw]
  case conv eq head _ =>
    obtain ⟨self, read⟩ := head rfl
    have change := model.closedEqual eq
    refine ⟨self.convert change, fun key e => ?_⟩
    obtain ⟨notPi, read⟩ := read key e
    refine ⟨by rw [change.meanings.2.chosen]; exact notPi, fun rel dx kt => ?_⟩
    obtain ⟨l, r⟩ := read (rel.convert change.symm) dx kt
    exact ⟨l.convert change, r⟩
  case litCase bs m b d s _ _ _ _ =>
    exact ⟨model.closedTerm (.litCase bs m b d s), fun _ e => by cases e⟩
  case split f m g p ms hs ix s _ _ _ _ _ =>
    exact ⟨model.closedTerm (.split f m g p ms hs ix s), fun _ e => by cases e⟩
  case call op fits app _ => exact ⟨model.closedTerm (.call op fits app), fun _ e => by cases e⟩
  all_goals
    refine ⟨model.closedTerm (by constructor! <;> assumption), fun key e => ?_⟩
    cases e

/-- related arguments of a table which evaluate to the shape of a tuple of the prefix are related
to it, read over the base of the tuple. -/
theorem Reads.spine (ts : List Tm) : ∀ {Γ : Ctx} {σ τ : Sub} {a b c t u : Tm} {key : Skeleton},
    Telescope S Γ ts → Env S Γ σ τ → Reads S (bound ts) σ u → u.skeleton = some key →
    SpineAt S (bound ts) τ a b c → Red S .deep b t → t.skeleton = some key →
    SpineAt S (bound ts) σ u u a ∧ ∃ t', Red S .deep c t' ∧ t'.skeleton = some key := by
  induction ts with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ reads k args _ _
    cases reads
    cases args
    cases k
    exact ⟨.nil, _, .deepNil, rfl⟩
  | cons A ts ih =>
    intro Γ σ τ a b c t u key types env reads k args deep kt
    cases reads with
    | @cons _ _ _ u₀ us head tail =>
      obtain ⟨k₀, k₁, e₀, e₁, rfl⟩ := key_cons k
      obtain ⟨self, read⟩ := head
      obtain ⟨_, read⟩ := read _ e₀
      cases args with
      | cons l r rest =>
        obtain ⟨x', s', _, _, dx, ds, kx, ks, same⟩ := deep_cons deep kt
        cases same
        obtain ⟨i, ty, sem⟩ := types.head
        have change : Related S (.sort i) (A.subst τ) (A.subst σ) := sem env.symm.left env.symm
        have pair := (l.symm.trans r).convert change
        obtain ⟨link, y', dy, ky⟩ := read pair dx kx
        have first := link.trans (l.convert change).symm
        have next := env.push ⟨i, ty⟩ (sem env.left env) first
        obtain ⟨spine, w, dw, kw⟩ := ih types.tail next tail e₁ rest ds ks
        exact ⟨.cons self first spine, _, .deepCons dy dw, by simp [Tm.skeleton, ky, kw]⟩

/-- the entry of a table gives an equation at every spelling of its arguments. -/
theorem TypedTable.entry {out a b c t : Tm} (h : TypedTable V p) (sigV : CheckedTables V)
    (sig : Ground S) (ext : Extends V S) (model : Interprets V S)
    (pres : ∀ {f F}, V.families f = some F → Nonempty (Presentation S f F))
    (found : S.primitives o = some p) (args : SpineAt S (bound p.args) blank a b c)
    (deep : Red S .deep b t) (entry : p.lookup t = some out) :
    (∃ t', Red S .deep c t' ∧ p.lookup t' = some out) ∧
      Equal S (.prim o b) out (p.result.instSpine a) ∧
      Related S (p.result.instSpine a) out out := by
  obtain ⟨key, kt, row⟩ := Option.bind_eq_some_iff.1 entry
  obtain ⟨u, ku, cu, co, tu, ty⟩ := h.entries _ _ row
  have reads : Reads S (bound p.args) blank u := tu.reading sigV sig ext model pres rfl
  have types := h.telescope ext model
  obtain ⟨spine, t', dc, kc⟩ := Reads.spine p.args types (.nil (τ := blank)) reads ku args deep kt
  obtain ⟨_, res⟩ := h.result
  have result := res.extend ext
  obtain ⟨_, change⟩ := h.results ext model spine
  have eq := Judg.primCompute found (p := p) (a := u) (out := out)
    (Option.bind_eq_some_iff.2 ⟨key, ku, row⟩) cu co tu.isSpine (model.closedFields tu).first.1 result
    (model.closedTerm ty).checked.left
  have moved : Equal S (.prim o a) out (p.result.instSpine u) :=
    .trans (.symm (.primCong found spine.second result)) eq
  refine ⟨⟨t', dc, Option.bind_eq_some_iff.2 ⟨key, kc, row⟩⟩, ?_, (model.closedTerm ty).convert change⟩
  exact .trans (.symm (.primCong found args.first.2 result)) (.convEq moved change.checked.equal)

/-- **a table call respects related arguments**, with no totality: both calls compute to one entry,
or neither computes. -/
theorem TypedTable.model (h : TypedTable V p) (sigV : CheckedTables V)
    (sig : Ground S) (ext : Extends V S) (model : Interprets V S)
    (pres : ∀ {f F}, V.families f = some F → Nonempty (Presentation S f F))
    (found : S.primitives o = some p) : TableModel S o p := by
  intro a b c args pair
  by_cases l : ∃ v, Red S .step (.prim o b) v
  · obtain ⟨out, step⟩ := l
    cases step with
    | prim found' deep entry =>
      rw [found] at found'; cases found'
      obtain ⟨⟨t', dc, kc⟩, eq, out_⟩ := h.entry sigV sig ext model pres found args deep entry
      exact out_.contracts pair eq (.step (.prim found deep entry) (.refl _))
        (.step (.prim found dc kc) (.refl _))
  by_cases r : ∃ v, Red S .step (.prim o c) v
  · obtain ⟨out, step⟩ := r
    cases step with
    | prim found' deep entry =>
      rw [found] at found'; cases found'
      obtain ⟨⟨t', dc, kc⟩, _⟩ := h.entry sigV sig ext model pres found args.swap deep entry
      exact (l ⟨_, .prim found dc kc⟩).elim
  obtain ⟨_, res⟩ := h.results ext model args
  obtain ⟨_, m, _⟩ := res.decode
  exact pair.blocked m (Neutral.blocked ⟨id, fun u s => l ⟨u, s⟩⟩)
    (Neutral.blocked ⟨id, fun u s => r ⟨u, s⟩⟩)

end LambdaP.Full.Open
