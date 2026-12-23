/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-23
-/

import LambdaP.Full.FieldWalk

/-!
# the result type of an applied method

after the fields and the recursion hypotheses are supplied, the body of the
method type reads as the motive applied to the constructed value.
-/

namespace LambdaP.Full

variable {S : Signature} {R : Runtime} {F : Family} {f j c : Nat} {M : Member} {C : Ctor}
  {p ms a hsp m : Tm}

/-- the result indices of a constructor form a scoped spine. -/
theorem Family.Checked.resultShape (h : F.Checked S) (mem : M ∈ F.members) (ctor : C ∈ M.ctors) :
    C.result.IsSpine ∧ C.result.Scoped (argContext F C.args).length := by
  cases h with
  | intro _ _ _ _ uses =>
    have u := uses _ _ _ (.result mem ctor)
    exact ⟨u.isSpine, u.fields_scoped⟩

/-- variables above a spine read the base below it. -/
theorem varSpine_shift_subst {s : Tm} (sp : s.IsSpine) (b : Sub) (n m : Nat) :
    (varSpine n (m + s.length)).subst (s.spineSub b) = (varSpine n m).subst b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [varSpine, varSpine, Tm.subst, Tm.subst, ih]
    congr 1
    show (s.spineSub b) (m + s.length + n) = b (m + n)
    rw [show m + s.length + n = (m + n) + s.length by omega, Tm.spine_tail sp]

/-- passing a whole field spine keeps the method and declaration substitutions in step. -/
theorem Agrees.fields (rest : List Arg) {before : List Arg} {σb l : Sub} {a c : Tm}
    (h : Agrees F before σb l)
    (args : SpineAt S R (entries f F.params.length (ordinals before) rest) l a a c) :
    Agrees F (before ++ rest) (a.spineSub σb)
      (fieldSub (entries f F.params.length (ordinals before) rest) a l) := by
  induction rest generalizing before σb l a c with
  | nil => cases args; rw [List.append_nil]; exact h
  | cons arg rest ih =>
    cases args with
    | @cons e es b x a₀ a₁ z s s' _ _ tail =>
      rw [show before ++ arg :: rest = (before ++ [arg]) ++ rest by simp]
      cases arg with
      | ordinary k t =>
        have next := ih (h.ordinary k t x) (by simpa [ordinals_snoc, Arg.isOrdinary] using tail)
        rw [ordinals_snoc] at next
        simpa [entries, fieldSub, Arg.isOrdinary, Tm.spineSub] using next
      | recursive k ds j ix =>
        have next := ih (h.recursive k ds j ix x) (by simpa [ordinals_snoc, Arg.isOrdinary] using tail)
        rw [ordinals_snoc] at next
        simpa [entries, fieldSub, Arg.isOrdinary, Tm.spineSub] using next


/-- **the body of a method type once fields and hypotheses are supplied** is the
motive applied to the constructed value. -/
theorem methodBody_inst (shape : C.result.IsSpine)
    (inScope : C.result.Scoped (argContext F C.args).length)
    (plen : p.length = F.params.length) (psp : p.IsSpine)
    (msp : ms.IsSpine) (mlen : ms.length = F.members.length)
    (asp : a.IsSpine) (alen : a.length = C.args.length)
    (hsp' : hsp.IsSpine) (hlen : hsp.length = (recursives [] 0 C.args).length)
    (get : ms.get j = some m)
    (agrees : Agrees F C.args (a.spineSub (ms.spineSub (p.spineSub blank)))
      (fieldSub (entries f F.params.length 0 C.args) a (p.spineSub blank))) :
    (Tm.app true
      (LambdaP.Full.apps (.var ((recursives [] 0 C.args).length + C.args.length +
        (F.members.length - 1 - j))) []
        (C.result.rename fun i => skip (flagsOf C.args) F.members.length i +
          (recursives [] 0 C.args).length))
      (.con f j c (varSpine F.params.length ((recursives [] 0 C.args).length + C.args.length +
        F.members.length)) (varSpine C.args.length (recursives [] 0 C.args).length))).subst
      (hsp.spineSub (a.spineSub (ms.spineSub (p.spineSub blank)))) =
    resultAt ms j (resultIndices f F C p a) (.con f j c p a) := by
  generalize total : (recursives [] 0 C.args).length = t at *
  have key := Tm.spine_get msp get (p.spineSub blank)
  rw [mlen] at key
  have motive : (hsp.spineSub (a.spineSub (ms.spineSub (p.spineSub blank))))
      (t + C.args.length + (F.members.length - 1 - j)) = m := by
    rw [show t + C.args.length + (F.members.length - 1 - j) =
      (C.args.length + (F.members.length - 1 - j)) + hsp.length by omega, Tm.spine_tail hsp',
      show C.args.length + (F.members.length - 1 - j) =
        (F.members.length - 1 - j) + a.length by omega, Tm.spine_tail asp]
    exact key
  have indices : (C.result.rename fun i => skip (flagsOf C.args) F.members.length i + t).subst
      (hsp.spineSub (a.spineSub (ms.spineSub (p.spineSub blank)))) =
      resultIndices f F C p a := by
    rw [Tm.subst_rename]
    unfold resultIndices
    refine Tm.subst_scoped _ _ _ _ inScope ?_
    intro i hi
    rw [show skip (flagsOf C.args) F.members.length i + t =
      skip (flagsOf C.args) F.members.length i + hsp.length by omega, Tm.spine_tail hsp']
    exact agrees i hi
  have shapeR := shape.rename fun i => skip (flagsOf C.args) F.members.length i + t
  have params : (varSpine F.params.length (t + C.args.length + F.members.length)).subst
      (hsp.spineSub (a.spineSub (ms.spineSub (p.spineSub blank)))) = p := by
    rw [show t + C.args.length + F.members.length = (C.args.length + F.members.length) + hsp.length
      by omega, varSpine_shift_subst hsp',
      show C.args.length + F.members.length = F.members.length + a.length by omega,
      varSpine_shift_subst asp, ← mlen, Tm.spine_offset msp, ← plen]
    exact Tm.spine_vars psp blank
  have fields : (varSpine C.args.length t).subst
      (hsp.spineSub (a.spineSub (ms.spineSub (p.spineSub blank)))) = a := by
    rw [← alen, ← hlen, Tm.spine_offset hsp', Tm.spine_vars asp]
  simp only [Tm.subst, LambdaP.Full.apps_subst _ _ shapeR, indices, params, fields, motive]
  simp [resultAt, get]

end LambdaP.Full
