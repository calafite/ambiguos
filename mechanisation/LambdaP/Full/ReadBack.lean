/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Statement

/-!
# reading a runtime value back at plain families

a runtime value which realises a term at a plain member is the retained tree of a typed
constructor tree convertible to the term. this is the last step of the proof of adequacy: the
decoding of the value is then convertible to the term. the induction is over the realisation
relation of the family, with the nested members read by earlier families.
-/

namespace LambdaP.Full

variable {S U : Signature} {R : Runtime} {f j c : Nat} {F : Family} {M : Member} {C : Ctor}

/-- a runtime value at a plain member is the retained tree of a typed constructor tree equal to
the term. -/
def BackAt (S : Signature) (R : Runtime) (g j : Nat) : Prop :=
  ∀ y v, Typed S y (.data g j .nil .nil) → (meaningOf S R (.data g j .nil .nil)).real y v →
    ∃ T, CtorTree S none T ∧ Typed S T (.data g j .nil .nil) ∧
      Equal S y T (.data g j .nil .nil) ∧ retainedTree S T = some v

/-- a field whose nested plain type can be read back. -/
def Arg.Backs (S : Signature) (R : Runtime) : Arg → Prop
  | .ordinary _ t => ∀ g j, t = .data g j .nil .nil → BackAt S R g j
  | .recursive _ _ _ _ => True

/-- what the readback proves at each mode of the realisation relation. -/
def BackClaim (S : Signature) (R : Runtime) (f : Nat) (F : Family) : RealMode → Prop
  | .value j ix a v => ix = .nil → ∃ T, CtorTree S none T ∧ Typed S T (.data f j .nil .nil) ∧
      Equal S a T (.data f j .nil .nil) ∧ retainedTree S T = some v
  | .fields args _ s v => (∀ a ∈ args, a.Plain ∧ a.Backs S R) → ∀ k, ∃ us,
      CtorTree S (some (args.map Arg.kept)) us ∧
      (∀ base, Judg S [] (.fields us (entries f F.params.length k args) base)) ∧
      (∀ base, Judg S [] (.fieldsEqual s us (entries f F.params.length k args) base)) ∧
      ∃ e, eraseWith S totalName Layout.openVars (.fields (args.map Arg.kept)) us = some e ∧
        e.toVal = some v
  | .function tele _ j indices x v => tele = [] → indices = .nil →
      ∃ T, CtorTree S none T ∧ Typed S T (.data f j .nil .nil) ∧
        Equal S x T (.data f j .nil .nil) ∧ retainedTree S T = some v

/-- the erasure of a constructor tree is the constructor applied to the erased fields. -/
theorem erase_con {p us e} (foundS : S.families f = some F) (member : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C)
    (he : eraseWith S totalName Layout.openVars (.fields (C.args.map Arg.kept)) us = some e) :
    erase S (.con f j c p us) = some (.con (tag f j c) e) := by
  simp [erase, eraseWith, foundS, member, ctor, he]

/-- a retained field is erased to a pair of the erased field and the erased rest. -/
theorem erase_fields_cons {a rest ks e₁ e₂} (h₁ : erase S a = some e₁)
    (h₂ : eraseWith S totalName Layout.openVars (.fields ks) rest = some e₂) :
    eraseWith S totalName Layout.openVars (.fields (true :: ks)) (.cons a rest) =
      some (.pair e₁ e₂) := by
  have h₁' : eraseWith S totalName Layout.openVars .term a = some e₁ := h₁
  simp only [eraseWith, h₁', h₂]
  rfl

/-- inversion of the erasure of a constructor tree. -/
theorem erase_con_inv {p us e} (foundS : S.families f = some F) (member : F.members[j]? = some M)
    (ctor : M.ctors[c]? = some C) (he : erase S (.con f j c p us) = some e) :
    ∃ e', eraseWith S totalName Layout.openVars (.fields (C.args.map Arg.kept)) us = some e' ∧
      e = .con (tag f j c) e' := by
  cases h : eraseWith S totalName Layout.openVars (.fields (C.args.map Arg.kept)) us with
  | none => simp [erase, eraseWith, foundS, member, ctor, h] at he
  | some e' =>
    rw [erase_con (p := p) foundS member ctor h] at he
    cases he
    exact ⟨e', rfl, rfl⟩

/-- inversion of the erasure of a retained field followed by the rest of the fields. -/
theorem erase_fields_cons_inv {a rest ks e}
    (he : eraseWith S totalName Layout.openVars (.fields (true :: ks)) (.cons a rest) = some e) :
    ∃ e₁ e₂, erase S a = some e₁ ∧
      eraseWith S totalName Layout.openVars (.fields ks) rest = some e₂ ∧ e = .pair e₁ e₂ := by
  cases h₁ : erase S a with
  | none =>
    have h₁' : eraseWith S totalName Layout.openVars .term a = none := h₁
    simp [eraseWith, h₁', Seq.seq] at he
  | some e₁ =>
    cases h₂ : eraseWith S totalName Layout.openVars (.fields ks) rest with
    | none =>
      have h₁' : eraseWith S totalName Layout.openVars .term a = some e₁ := h₁
      simp [eraseWith, h₁', h₂, Seq.seq] at he
    | some e₂ =>
      rw [erase_fields_cons h₁ h₂] at he
      cases he
      exact ⟨e₁, e₂, rfl, rfl, rfl⟩

/-- inversion of the value of erased code which is a pair. -/
theorem toVal_pair {a b : Expr} {v} (h : (Expr.pair a b).toVal = some v) :
    ∃ v₁ v₂, a.toVal = some v₁ ∧ b.toVal = some v₂ ∧ v = .pair v₁ v₂ := by
  cases h₁ : a.toVal with
  | none => simp [Expr.toVal, h₁] at h
  | some v₁ =>
    cases h₂ : b.toVal with
    | none => simp [Expr.toVal, h₁, h₂] at h
    | some v₂ =>
      simp [Expr.toVal, h₁, h₂] at h
      exact ⟨v₁, v₂, rfl, rfl, h.symm⟩

/-- a retained tree is the value of the erased code of the term. -/
theorem retainedTree_eq {T v} (h : retainedTree S T = some v) :
    ∃ e, erase S T = some e ∧ e.toVal = some v := by
  simpa only [retainedTree, Option.bind_eq_some_iff] using h

/-- **readback**: the runtime value which realises a term at a plain member is the retained tree of
a typed constructor tree convertible to the term. -/
theorem DataReal.back (ext : Extends U S) (foundU : U.families f = some F) (chk : F.Checked U)
    (plainF : F.Plain) (nested : ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ a ∈ C.args, a.Backs S R)
    {m} (h : DataReal S R (meaningOf S R) f F .nil m) : BackClaim S R f F m := by
  have hp : F.params = [] := plainF.1
  have hl : F.params.length = 0 := by rw [hp]; rfl
  have foundS : S.families f = some F := ext.families foundU
  induction h with
  | @value j ix a c' C M p₁ a₁ v member ctor red _ ihf =>
    intro hix
    subst hix
    have hM := plainF.2 M (List.mem_of_getElem? member)
    have hC := hM.2 C (List.mem_of_getElem? ctor)
    have hri : ∀ x, resultIndices f F C .nil x = .nil := by
      intro x
      simp [resultIndices, hC.1, Tm.subst]
    obtain ⟨dp, -⟩ := red.2.1.conInv foundS member ctor
    rw [hp] at dp
    have hp₁ : p₁ = .nil := dp.fields_nil
    subst hp₁
    obtain ⟨us, cs, tU, eS, e, he, hv⟩ :=
      ihf (fun a ha => ⟨hC.2 a ha, nested M (List.mem_of_getElem? member) C
        (List.mem_of_getElem? ctor) a ha⟩) 0
    have nilS : Judg S [] (.fields .nil (bound F.params) blank) := by rw [hp]; exact .nil
    have nilEq : Judg S [] (.fieldsEqual .nil .nil (bound F.params) blank) := by
      rw [hp]; exact .nilEq
    have noIx : ∀ {V : Signature}, Judg V [] (.fields .nil (bound M.indices) (Tm.spineSub .nil blank)) := by
      intro V
      rw [hM.1]; exact .nil
    have typedT : Typed S (.con f j c' .nil us) (.data f j .nil .nil) := by
      have d := Judg.con foundS member ctor nilS (tU _)
        (by rw [hri]; exact (chk.extend ext).form foundS member nilS noIx)
      rwa [hri] at d
    have eqNode : Equal S (.con f j c' .nil a₁) (.con f j c' .nil us) (.data f j .nil .nil) := by
      have form : Judg S [] (.typed (.data f j .nil (resultIndices f F C .nil a₁))
          (.sort F.level)) := by
        rw [hri]; exact (chk.extend ext).form foundS member nilS noIx
      have d := Judg.conCong foundS member ctor nilEq (eS _) form
      rwa [hri] at d
    refine ⟨.con f j c' .nil us, .con foundS member ctor cs, typedT, .trans red.2.2 eqNode, ?_⟩
    simp only [retainedTree, erase_con foundS member ctor he, Option.bind_some, Expr.toVal, hv,
      Option.map_some]
  | done =>
    intro _ k
    exact ⟨.nil, .nil, fun _ => .nil, fun _ => .nilEq, .nil, by simp [eraseWith], rfl⟩
  | @kept t rest b x s w v el real tail ih =>
    intro plain k'
    obtain ⟨⟨-, shape⟩, backs⟩ := plain _ (List.mem_cons_self ..)
    obtain ⟨us, cs, tU, eS, e, he, hv⟩ := ih (fun a ha => plain a (List.mem_cons_of_mem _ ha)) (k' + 1)
    rcases shape with rfl | ⟨g, j', rfl⟩
    · have r : (meaningOf S R .litTy).real x w := real
      rw [Interp.chosen (lit_meaning S R)] at r
      obtain ⟨n, rx, rfl⟩ := r
      refine ⟨.cons (.lit n) us, .keep .lit cs, fun _ => .cons .lit (tU _), fun _ => .consEq rx.2.2 (eS _),
        .pair (.lit n) e, erase_fields_cons rfl he, by simp [Expr.toVal, hv]⟩
    · have r : (meaningOf S R (.data g j' .nil .nil)).real x w := real
      obtain ⟨T, cT, tT, eT, rT⟩ := backs g j' rfl x w el.1 r
      obtain ⟨eT', hT, hw⟩ := retainedTree_eq rT
      refine ⟨.cons T us, .keep cT cs, fun _ => .cons tT (tU _), fun _ => .consEq eT (eS _),
        .pair eT' e, erase_fields_cons hT he, by simp [Expr.toVal, hw, hv]⟩
  | dropped =>
    intro plain _
    obtain ⟨⟨hk, _⟩, _⟩ := plain _ (List.mem_cons_self ..)
    cases hk
  | @keptRec tele j indices rest b x s w v fn tail ihfn ihtail =>
    intro plain k'
    obtain ⟨⟨-, rfl, rfl⟩, -⟩ := plain _ (List.mem_cons_self ..)
    obtain ⟨T, cT, tT, eT, rT⟩ := ihfn rfl rfl
    obtain ⟨us, cs, tU, eS, e, he, hv⟩ := ihtail (fun a ha => plain a (List.mem_cons_of_mem _ ha)) k'
    obtain ⟨eT', hT, hw⟩ := retainedTree_eq rT
    have ety : ∀ base, ((Arg.recursive true [] j Tm.nil).type f F.params.length k').subst base =
        .data f j .nil .nil := by
      intro base
      simp [Arg.type, pis, hl, varSpine, Tm.subst]
    refine ⟨.cons T us, .keep cT cs, fun _ => .cons (by rw [ety]; exact tT) (tU _),
      fun _ => .consEq (by rw [ety]; exact eT) (eS _), .pair eT' e, erase_fields_cons hT he,
      by simp [Expr.toVal, hw, hv]⟩
  | droppedRec =>
    intro plain _
    obtain ⟨⟨hk, _⟩, _⟩ := plain _ (List.mem_cons_self ..)
    cases hk
  | @child b j indices x v _ ih =>
    intro _ hi
    subst hi
    exact ih rfl
  | keptArg => intro h; cases h
  | droppedArg => intro h; cases h

/-- **readback at every plain member of the prefix**, by induction on the declarations: the fields
of a family only mention earlier families. -/
theorem Ordered.plainBack (sig : Ordered U) :
    ∀ {S : Signature} {R : Runtime}, Extends U S → Interprets U S R →
      (∀ f F, U.families f = some F → F.Plain) →
      ∀ g G j M, U.families g = some G → G.members[j]? = some M → BackAt S R g j := by
  induction sig with
  | empty =>
    intro S R _ _ _ g G j M found
    cases found
  | @family V f F prev fresh chk ih =>
    intro S R ext ih' plain g G j M found member
    have e : Extends V (V.family f F) := Extends.family F fresh
    have ihV := ih (e.trans ext) (fun d => ih' (d.extend e)) fun g G h => plain g G (e.families h)
    by_cases hg : g = f
    · subst hg
      have same : (V.family g F).families g = some F := by simp [Signature.family, insertAt]
      rw [same] at found
      cases found
      intro y v _ real
      have plainF := plain _ _ same
      have hM := plainF.2 M (List.mem_of_getElem? member)
      have params : Parameters S R F .nil := by unfold Parameters; rw [plainF.1]; exact .nil
      have indices : SpineAt S R (bound M.indices) (Tm.spineSub .nil blank) .nil .nil .nil := by
        rw [hM.1]; exact .nil
      obtain ⟨d⟩ := (chk.extend e).presentation ext ih' (ext.families same)
      have m := d.meaning member params indices
      rw [Interp.chosen m] at real
      refine (DataReal.back ext same (chk.extend e) plainF ?_ real) rfl
      intro M' hM' C hC a ha
      cases a with
      | recursive => trivial
      | ordinary k t =>
        intro g' j' ht
        subst ht
        obtain ⟨before, after, split⟩ := List.append_of_mem ha
        obtain ⟨i, ty⟩ : ∃ i, Judg V ((before.filterMap Arg.ordinary?).reverse ++ F.params.reverse)
            (.typed (.data g' j' .nil .nil) (.sort i)) := by
          cases chk with
          | intro _ _ _ types _ => exact ⟨_, types _ _ (Declared.ordinary hM' hC split)⟩
        obtain ⟨G', M'', hG', hM''⟩ := ty.dataHead
        exact ihV g' G' j' M'' hG' hM''
    · have foundV : V.families g = some G := by
        simpa [Signature.family, insertAt, hg] using found
      exact ihV g G j M foundV member
  | @operation V o p prev fresh check ih =>
    intro S R ext ih' plain g G j M found member
    have e : Extends V (V.operation o p) := Extends.operation p fresh
    exact ih (e.trans ext) (fun d => ih' (d.extend e)) (fun g G h => plain g G (e.families h))
      g G j M found member
  | @define V g₀ A body prev fresh check ih =>
    intro S R ext ih' plain g G j M found member
    have e : Extends V (V.define g₀ A body) := Extends.define A body fresh
    exact ih (e.trans ext) (fun d => ih' (d.extend e)) (fun g G h => plain g G (e.families h))
      g G j M found member
  | @higher V _ ks _ _ prev fresh _ _ ih =>
    intro S R ext ih' plain g G j M found member
    have e := Extends.higher ks fresh
    exact ih (e.trans ext) (fun d => ih' (d.extend e)) (fun g G h => plain g G (e.families h))
      g G j M found member

/-- **adequacy of erasure for plain programs, given the realisation of erasure.** a closed
erasable term at an observation type, whose erasure runs to a value, is convertible to the
decoding of the value. the realisation lemma is the only assumption: it says that the model
accounts for the runs of erased code. -/
theorem Ordered.plain_adequate {P : Program} (sig : Ordered P.sig)
    (plain : ∀ f F, P.sig.families f = some F → F.Plain) (R : Runtime)
    (real : Realisation P R) : Adequate P R := by
  intro hR A u v e steps unfoldings obs ty erasable he ev quote dec
  have model : Interprets P.sig P.sig R := sig.plainModel plain R
  have rl := real hR ty erasable he ev
  obtain ⟨⟨i, tyA⟩, fo⟩ := obs
  rcases fo.plain sig .nil plain with eq | ⟨g, G, j, foundG, plainG, ⟨M, member⟩, eq⟩
  · have sorts : Related P.sig R (.sort 0) A .litTy := model.equality eq
    obtain ⟨T, m, n⟩ := sorts.decode
    have eT : meaningOf P.sig R A = litSem P.sig := by
      rw [m.chosen]
      exact (n.unique (lit_meaning P.sig R))
    rw [eT] at rl
    obtain ⟨n, ru, rfl⟩ := rl
    have tC : Typed P.sig (.lit n) A := .conv .lit (.symm eq)
    have eqC : Equal P.sig u (.lit n) A := .convEq ru.2.2 (.symm eq)
    have tree : retainedTree P.sig (.lit n) = some (.lit n) := rfl
    exact .trans eqC (.symm (dec (.lit n) (.lit n) .lit tC tree))
  · have sorts : Related P.sig R (.sort G.level) A (.data g j .nil .nil) := model.equality eq
    obtain ⟨T, m, n⟩ := sorts.decode
    have same : meaningOf P.sig R A = meaningOf P.sig R (.data g j .nil .nil) := by
      rw [m.chosen, n.chosen]
    have tD : Typed P.sig u (.data g j .nil .nil) := .conv ty eq
    rw [same] at rl
    obtain ⟨T', cT, tT, eT, rT⟩ :=
      sig.plainBack (Extends.refl P.sig) model plain g G j M foundG member u v tD rl
    have tA : Typed P.sig T' A := .conv tT (.symm eq)
    have eA : Equal P.sig u T' A := .convEq eT (.symm eq)
    exact .trans eA (.symm (dec T' v cT tA rT))

/-- **the theorem of the paper for plain programs**, given the realisation of erasure: the kernel
claims hold, and so does adequacy. -/
theorem Ordered.plain_pure {P : Program} (sig : Ordered P.sig)
    (plain : ∀ f F, P.sig.families f = some F → F.Plain) (R : Runtime)
    (real : Realisation P R) : PureTheorem P R :=
  ⟨sig.plain_pureKernel plain R, sig.plain_adequate plain R real⟩

end LambdaP.Full
