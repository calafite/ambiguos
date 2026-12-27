/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-27
-/

import LambdaP.Raw.Conversion

/-!
# raw conversion does not depend on later declarations

a term typed in a signature mentions only its declarations, and so does everything it reduces to.
so two terms of a prefix which convert in a later signature already convert in the prefix. this is
the untyped half of the conservativity of later families, tables and definitions.
-/

set_option autoImplicit false

namespace LambdaP.Full

variable {S U : Signature}

/-- every family, table and definition which the term mentions is declared. -/
def Tm.In (U : Signature) : Tm → Prop
  | .pi _ a b | .lam _ a b | .app _ a b | .abort a b | .refl a b | .cons a b | .branch _ a b =>
      a.In U ∧ b.In U
  | .letE _ t a b | .id t a b => t.In U ∧ a.In U ∧ b.In U
  | .jElim a x p d y q => a.In U ∧ x.In U ∧ p.In U ∧ d.In U ∧ y.In U ∧ q.In U
  | .litCase p bs d s => p.In U ∧ bs.In U ∧ d.In U ∧ s.In U
  | .prim o a => (∃ p, U.primitives o = some p) ∧ a.In U
  | .const g => ∃ d, U.definitions g = some d
  | .call g _ a => (∃ d, U.definitions g = some d) ∧ a.In U
  | .data f _ p ix => (∃ F, U.families f = some F) ∧ p.In U ∧ ix.In U
  | .con f _ _ p a => (∃ F, U.families f = some F) ∧ p.In U ∧ a.In U
  | .elim f _ p ms hs ix s | .split f _ p ms hs ix s =>
      (∃ F, U.families f = some F) ∧ p.In U ∧ ms.In U ∧ hs.In U ∧ ix.In U ∧ s.In U
  | _ => True

/-- a term over a prefix is a term over the extension. -/
theorem Tm.In.extend {t : Tm} (h : t.In U) (ext : Extends U S) : t.In S := by
  induction t <;> simp only [Tm.In] at * <;> try grind
  case prim ih => exact ⟨⟨_, ext.primitives h.1.choose_spec⟩, ih h.2⟩
  case const => exact ⟨_, ext.definitions h.choose_spec⟩
  case call ih => exact ⟨⟨_, ext.definitions h.1.choose_spec⟩, ih h.2⟩
  case data iha ihb => exact ⟨⟨_, ext.families h.1.choose_spec⟩, iha h.2.1, ihb h.2.2⟩
  case con iha ihb => exact ⟨⟨_, ext.families h.1.choose_spec⟩, iha h.2.1, ihb h.2.2⟩
  case elim ihp ihm ihh ihi ih =>
    obtain ⟨f, a, b, c, d, e⟩ := h
    exact ⟨⟨_, ext.families f.choose_spec⟩, ihp a, ihm b, ihh c, ihi d, ih e⟩
  case split ihp ihm ihh ihi ih =>
    obtain ⟨f, a, b, c, d, e⟩ := h
    exact ⟨⟨_, ext.families f.choose_spec⟩, ihp a, ihm b, ihh c, ihi d, ih e⟩

/-- renaming keeps the declarations of a term. -/
theorem Tm.In.rename {t : Tm} (h : t.In U) (r : Ren) : (t.rename r).In U := by
  induction t generalizing r <;> simp only [Tm.In, Tm.rename] at * <;> grind

/-- substitution keeps the declarations of a term. -/
theorem Tm.In.subst {t : Tm} (h : t.In U) : ∀ {σ : Sub}, (∀ i, (σ i).In U) → (t.subst σ).In U := by
  have up : ∀ {σ : Sub}, (∀ i, (σ i).In U) → ∀ i, (σ.up i).In U := by
    intro σ hs i
    cases i with
    | zero => trivial
    | succ i => exact (hs i).rename _
  induction t <;> intro σ hs <;> simp only [Tm.In, Tm.subst] at *
  case var n => exact hs n
  case pi iha ihb | lam iha ihb => exact ⟨iha h.1 hs, ihb h.2 (up hs)⟩
  case letE iht iha ihb => exact ⟨iht h.1 hs, iha h.2.1 hs, ihb h.2.2 (up hs)⟩
  all_goals grind

/-- extending a substitution by a term over the signature. -/
theorem Sub.In.cons {a : Tm} {σ : Sub} (ha : a.In U) (h : ∀ i, (σ i).In U) :
    ∀ i, (Sub.cons a σ i).In U := by
  intro i
  cases i with
  | zero => exact ha
  | succ i => exact h i

/-- a substitution under several binders. -/
theorem Sub.In.upN {σ : Sub} (h : ∀ i, (σ i).In U) : ∀ n i, (Sub.upN n σ i).In U
  | 0, i => h i
  | _ + 1, 0 => trivial
  | n + 1, i + 1 => (Sub.In.upN h n i).rename _

/-- the closed default is a term over every signature. -/
theorem blank_in (i : Nat) : (blank i).In U := trivial

/-- the substitution of a spine over the signature. -/
theorem Tm.In.spineSub {s : Tm} (h : s.In U) : ∀ {σ : Sub}, (∀ i, (σ i).In U) →
    ∀ i, (s.spineSub σ i).In U := by
  induction s <;> intro σ hs <;> try exact hs
  case cons ih => exact ih h.2 (Sub.In.cons h.1 hs)

/-- the substitution of a field spine over the signature. -/
theorem Tm.In.fieldSub {s : Tm} (h : s.In U) : ∀ (es : List Entry) {σ : Sub}, (∀ i, (σ i).In U) →
    ∀ i, (fieldSub es s σ i).In U := by
  induction s <;> intro es σ hs <;> cases es <;> try exact hs
  case cons.cons ih e es =>
    refine ih h.2 es ?_
    split
    · exact Sub.In.cons h.1 hs
    · exact hs

/-- applications of a term over the signature. -/
theorem Tm.In.apps {s : Tm} (h : s.In U) : ∀ {f : Tm} (ks : List Bool), f.In U → (apps f ks s).In U := by
  induction s <;> intro f ks hf <;> cases ks <;> try exact hf
  case cons.nil ih => exact ih h.2 [] ⟨hf, h.1⟩
  case cons.cons ih k ks => exact ih h.2 ks ⟨hf, h.1⟩

/-- the parts of an application over the signature. -/
theorem Tm.In.apps_parts {s : Tm} : ∀ {f : Tm} {ks : List Bool}, s.IsSpine →
    (LambdaP.Full.apps f ks s).In U → f.In U ∧ s.In U := by
  induction s with
  | cons a t _ ih =>
    intro f ks spine h
    cases ks <;> obtain ⟨⟨hf, ha⟩, ht⟩ := ih spine h <;> exact ⟨hf, ha, ht⟩
  | nil => intro f ks _ h; cases ks <;> exact ⟨h, trivial⟩
  | _ => intro _ _ spine; exact spine.elim

/-- a member of a spine over the signature. -/
theorem Tm.In.get {s m : Tm} (h : s.In U) : ∀ {n}, s.get n = some m → m.In U := by
  induction s <;> intro n e <;> try (simp only [Tm.get, reduceCtorEq] at e)
  case cons ih =>
    cases n with
    | zero => cases e; exact h.1
    | succ n => exact ih h.2 e

/-- a branch of a table over the signature. -/
theorem Tm.In.find {s b : Tm} (h : s.In U) : ∀ {v}, s.find v = some b → b.In U := by
  induction s <;> intro v e <;> try (simp only [Tm.find, reduceCtorEq] at e)
  case branch ih =>
    split at e
    · cases e; exact h.1
    · exact ih h.2 e

/-- a table is over the signature when its branches are. -/
theorem Tm.IsBranches.declared {bs : Tm} (h : bs.IsBranches)
    (bodies : ∀ v b, bs.find v = some b → b.In U) : bs.In U := by
  induction bs with
  | nil => trivial
  | branch v b rest _ ih =>
    refine ⟨bodies v b (by simp [Tm.find]), ih h.2 ?_⟩
    intro w a f
    have ne : v ≠ w := by rintro rfl; rw [h.1] at f; cases f
    exact bodies w a (by simp [Tm.find, ne, f])
  | _ => exact h.elim

/-- the names which a judgement determines. -/
def Form.Names (U : Signature) : Form → Prop
  | .typed t _ | .fields t _ _ => t.In U
  | _ => True

/-- **a typed term mentions only declared names.** -/
theorem Judg.declared {Γ : Ctx} {J : Form} (d : Judg U Γ J) : J.Names U := by
  induction d <;> simp only [Form.Names, Tm.In] at *
  case litCase branches _ _ _ _ p bs d s =>
    obtain ⟨n, hn⟩ := Tm.fresh _
    exact ⟨p, branches.declared bs, d n (hn n (Nat.le_refl _)), s⟩
  case call fits _ ih => exact Tm.In.apps_parts fits.isSpine ih
  all_goals grind

/-- what the declarations of a signature mention. -/
structure Signature.Named (U : Signature) : Prop where
  domain : ∀ {f F}, U.families f = some F → ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ k tele j ix,
    Arg.recursive k tele j ix ∈ C.args → (∀ d ∈ tele, d.2.In U) ∧ ix.In U
  entry : ∀ {o p}, U.primitives o = some p → ∀ {key out}, p.table key = some out → out.In U
  body : ∀ {g A b}, U.definitions g = some (A, b) → b.In U

/-- a checked signature mentions only its own names. -/
theorem Ordered.named (sig : Ordered U) : U.Named := by
  refine ⟨?_, ?_, ?_⟩
  · intro f F found M hM C hC k tele j ix mem
    obtain ⟨before, after, shape⟩ := List.append_of_mem mem
    cases sig.checked.family found with
    | intro targets _ _ types uses =>
      constructor
      · intro d hd
        obtain ⟨l, r, split⟩ := List.append_of_mem hd
        exact (types _ _ (.domain hM hC shape split)).declared
      · have small := targets M hM C hC k tele j ix mem
        exact (uses _ _ _ (.child hM hC shape (List.getElem?_eq_getElem small))).declared
  · intro o p found key out entry
    have fromPrefix : ∃ V, Extends V U ∧ p.Checked V := by
      clear entry
      induction sig with
      | empty => cases found
      | family _ fresh _ ih => exact (ih found).imp fun _ h => ⟨h.1.trans (.family _ fresh), h.2⟩
      | define _ fresh _ ih => exact (ih found).imp fun _ h => ⟨h.1.trans (.define _ _ fresh), h.2⟩
      | operation _ fresh check ih =>
        change insertAt _ _ _ _ = _ at found
        unfold insertAt at found
        split at found
        · cases found; exact ⟨_, .operation _ fresh, check⟩
        · exact (ih found).imp fun _ h => ⟨h.1.trans (.operation _ fresh), h.2⟩
      | higher _ fresh _ _ ih => exact (ih found).imp fun _ h => ⟨h.1.trans (.higher _ fresh), h.2⟩
    obtain ⟨V, ext, check⟩ := fromPrefix
    obtain ⟨_, _, _, _, _, _, ty, _⟩ := check.entries key out entry
    exact ty.declared.extend ext
  · intro g A b found
    induction sig with
    | empty => cases found
    | family _ fresh _ ih => exact (ih found).extend (.family _ fresh)
    | operation _ fresh _ ih => exact (ih found).extend (.operation _ fresh)
    | higher _ fresh _ _ ih => exact (ih found).extend (.higher _ fresh)
    | define _ fresh check ih =>
      change insertAt _ _ _ _ = _ at found
      unfold insertAt at found
      split at found
      · cases found; exact Tm.In.extend (Judg.declared check.2.2.2) (.define _ _ fresh)
      · exact (ih found).extend (.define _ _ fresh)

/-- abstractions over a substituted telescope. -/
theorem Tm.In.lams {b : Tm} (hb : b.In U) {σ : Sub} (hs : ∀ i, (σ i).In U) :
    ∀ (tele : List (Bool × Tm)) (t : Nat), (∀ d ∈ tele, d.2.In U) →
      (lams (substTele σ t tele) b).In U
  | [], _, _ => hb
  | d :: rest, t, h =>
    ⟨(h d (List.mem_cons_self ..)).subst (Sub.In.upN hs t),
      Tm.In.lams hb hs rest (t + 1) fun e m => h e (List.mem_cons_of_mem _ m)⟩

/-- the spine of variables mentions no declaration. -/
theorem varSpine_in : ∀ (n k : Nat), (varSpine n k).In U
  | 0, _ => trivial
  | n + 1, k => ⟨trivial, varSpine_in n k⟩

/-- the recursion hypotheses mention only declared names. -/
theorem hypotheses_in (f : Nat) {F : Family} (found : U.families f = some F) {p ms hs a : Tm}
    {b : Sub} (hp : p.In U) (hms : ms.In U) (hhs : hs.In U) (hb : ∀ i, (b i).In U) (ha : a.In U) :
    ∀ (recs : List (Nat × List Bool × Bool × List (Bool × Tm) × Nat × Tm)) (es : List Entry),
      (∀ r ∈ recs, (∀ d ∈ r.2.2.2.1, d.2.In U) ∧ r.2.2.2.2.2.In U) →
      (hypotheses f p ms hs b a recs es).In U
  | [], _, _ => trivial
  | r :: rest, es, h => by
    have here := h r (List.mem_cons_self ..)
    have sub := ha.fieldSub (es.take r.1) hb
    refine ⟨Tm.In.lams ?_ sub _ _ here.1,
      hypotheses_in f found hp hms hhs hb ha rest es fun e m => h e (List.mem_cons_of_mem _ m)⟩
    refine ⟨⟨F, found⟩, hp.rename _, hms.rename _, hhs.rename _,
      here.2.subst (Sub.In.upN sub _), Tm.In.apps (varSpine_in _ _) _ (Tm.In.rename ?_ _)⟩
    cases e : a.get r.1 with
    | none => trivial
    | some m => exact ha.get e

/-- the recursive fields come from the arguments. -/
theorem recursives_mem : ∀ (args : List Arg) (flags : List Bool) (n : Nat),
    ∀ r ∈ recursives flags n args, .recursive r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 ∈ args
  | [], _, _, _, h => by cases h
  | .ordinary _ _ :: rest, _, _, r, h => List.mem_cons_of_mem _ (recursives_mem rest _ _ r h)
  | .recursive _ _ _ _ :: rest, _, _, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (recursives_mem rest _ _ r h)

/-- **reduction of a term over a prefix is a reduction in the prefix**, and stays over it. -/
theorem Par.restrict {t u : Tm} (named : U.Named) (ext : Extends U S) (h : Par S t u) :
    t.In U → Par U t u ∧ u.In U := by
  induction h <;> intro known <;> simp only [Tm.In] at known
  case beta ihb iha =>
    have b := ihb known.1.2
    have a := iha known.2
    exact ⟨.beta b.1 a.1, b.2.subst (Sub.In.cons a.2 fun _ => trivial)⟩
  case zeta iha ihb =>
    have a := iha known.2.1
    have b := ihb known.2.2
    exact ⟨.zeta a.1 b.1, b.2.subst (Sub.In.cons a.2 fun _ => trivial)⟩
  case jRefl ih =>
    have d := ih known.2.2.2.1
    exact ⟨.jRefl d.1, d.2⟩
  case litBranch table found _ ih =>
    have b := ih (known.2.1.find found)
    exact ⟨.litBranch table found b.1, b.2⟩
  case litFallback table found _ ih =>
    have d := ih known.2.2.1
    exact ⟨.litFallback table found d.1, d.2⟩
  case compute pr _ found entry closed =>
    obtain ⟨⟨p, here⟩, _⟩ := known
    have same := ext.primitives here
    rw [found] at same; cases same
    obtain ⟨key, _, row⟩ := Option.bind_eq_some_iff.1 entry
    exact ⟨.compute here entry closed, named.entry here row⟩
  case unfold found closed =>
    obtain ⟨⟨A, b⟩, here⟩ := known
    have same := ext.definitions here
    rw [found] at same; cases same
    exact ⟨.unfold here closed, named.body here⟩
  case iota family member ctor ps as_ here _ _ _ _ get ihp ihms ihhs iha =>
    obtain ⟨⟨F, found⟩, kp, kms, khs, _, _, _, ka⟩ := known
    have same := ext.families found
    rw [family] at same; cases same
    have p := ihp kp
    have ms := ihms kms
    have hs := ihhs khs
    have a := iha ka
    refine ⟨.iota found member ctor ps as_ here p.1 ms.1 hs.1 a.1 get, .apps (hypotheses_in _ found
      p.2 ms.2 hs.2 (p.2.spineSub blank_in) a.2 _ _ fun r m => ?_) _ (.apps a.2 _ (hs.2.get get))⟩
    exact named.domain found _ (List.mem_of_getElem? member) _ (List.mem_of_getElem? ctor) _ _ _ _
      (recursives_mem _ _ _ r m)
  case table p p' bs bs' d d' s s' _ left right same _ _ _ ihp ihb ihd ihs =>
    have p := ihp known.1
    have d := ihd known.2.2.1
    have s := ihs known.2.2.2
    have bodies : ∀ v b b', bs.find v = some b → bs'.find v = some b' → Par U b b' ∧ b'.In U :=
      fun v b b' e e' => ihb v b b' e e' (known.2.1.find e)
    refine ⟨.table p.1 left right same (fun v b b' e e' => (bodies v b b' e e').1) d.1 s.1,
      p.2, right.declared fun v b' e' => ?_, d.2, s.2⟩
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 ((same v).trans (by rw [e']; rfl))
    exact (bodies v b b' e e').2
  case litCase ihp ihb ihd ihs =>
    have p := ihp known.1
    have b := ihb known.2.1
    have d := ihd known.2.2.1
    have s := ihs known.2.2.2
    exact ⟨.litCase p.1 b.1 d.1 s.1, p.2, b.2, d.2, s.2⟩
  case prim ih => exact ⟨.prim (ih known.2).1, known.1, (ih known.2).2⟩
  case const => exact ⟨.const _, known⟩
  case call ih => exact ⟨.call (ih known.2).1, known.1, (ih known.2).2⟩
  case callApps fits _ ih => exact ⟨.callApps fits (ih known.2).1, (ih known.2).2.apps _ known.1⟩
  case jElim iha ihx ihp ihd ihy ihq =>
    obtain ⟨ka, kx, kp, kd, ky, kq⟩ := known
    exact ⟨.jElim (iha ka).1 (ihx kx).1 (ihp kp).1 (ihd kd).1 (ihy ky).1 (ihq kq).1,
      (iha ka).2, (ihx kx).2, (ihp kp).2, (ihd kd).2, (ihy ky).2, (ihq kq).2⟩
  case elim ihp ihms ihhs ihix ih =>
    obtain ⟨f, kp, km, kh, ki, k⟩ := known
    exact ⟨.elim (ihp kp).1 (ihms km).1 (ihhs kh).1 (ihix ki).1 (ih k).1,
      f, (ihp kp).2, (ihms km).2, (ihhs kh).2, (ihix ki).2, (ih k).2⟩
  case split ihp ihms ihhs ihix ih =>
    obtain ⟨f, kp, km, kh, ki, k⟩ := known
    exact ⟨.split (ihp kp).1 (ihms km).1 (ihhs kh).1 (ihix ki).1 (ih k).1,
      f, (ihp kp).2, (ihms km).2, (ihhs kh).2, (ihix ki).2, (ih k).2⟩
  case splitElim ihp ihms ihhs ihix ih =>
    obtain ⟨f, kp, km, kh, ki, k⟩ := known
    exact ⟨.splitElim (ihp kp).1 (ihms km).1 (ihhs kh).1 (ihix ki).1 (ih k).1,
      f, (ihp kp).2, (ihms km).2, (ihhs kh).2, (ihix ki).2, (ih k).2⟩
  case data iha ihb =>
    exact ⟨.data (iha known.2.1).1 (ihb known.2.2).1, known.1, (iha known.2.1).2, (ihb known.2.2).2⟩
  case con iha ihb =>
    exact ⟨.con (iha known.2.1).1 (ihb known.2.2).1, known.1, (iha known.2.1).2, (ihb known.2.2).2⟩
  case letE iht iha ihb =>
    obtain ⟨t, a, b⟩ := known
    exact ⟨.letE (iht t).1 (iha a).1 (ihb b).1, (iht t).2, (iha a).2, (ihb b).2⟩
  case id iht iha ihb =>
    obtain ⟨t, a, b⟩ := known
    exact ⟨.id (iht t).1 (iha a).1 (ihb b).1, (iht t).2, (iha a).2, (ihb b).2⟩
  case var | sort | void | litTy | lit | byRun | nil => all_goals exact ⟨.rfl' _, trivial⟩
  all_goals
    rename_i iha ihb
    have a := iha known.1
    have b := ihb known.2
    exact ⟨by constructor!; exact a.1; exact b.1, a.2, b.2⟩

/-- many steps from a term over a prefix. -/
theorem Pars.restrict {t u : Tm} (named : U.Named) (ext : Extends U S) (h : Pars S t u) :
    t.In U → Pars U t u ∧ u.In U := by
  induction h with
  | refl => exact fun k => ⟨.refl _, k⟩
  | step one _ ih =>
    intro k
    have a := one.restrict named ext k
    have b := ih a.2
    exact ⟨.step a.1 b.1, b.2⟩

/-- **raw conversion of terms over a prefix is conversion in the prefix.** -/
theorem Conv.restrict {t u : Tm} (named : U.Named) (ext : Extends U S) (h : Conv S t u)
    (ht : t.In U) (hu : u.In U) : Conv U t u := by
  obtain ⟨v, a, b⟩ := h
  exact ⟨v, (a.restrict named ext ht).1, (b.restrict named ext hu).1⟩

/-- **later declarations prove no new raw conversion** between typed terms of a prefix. -/
theorem Judg.reflectRaw {Γ Γ' Δ : Ctx} {t u A B C : Tm} (sig : Ordered U) (ext : Extends U S)
    (eq : Judg S Δ (.equal t u C)) (dt : Judg U Γ (.typed t A)) (du : Judg U Γ' (.typed u B)) :
    Conv U t u :=
  eq.conv_raw.restrict sig.named ext dt.declared du.declared

end LambdaP.Full
