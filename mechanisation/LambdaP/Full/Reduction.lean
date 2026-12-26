/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Substitution

/-!
# deterministic weak head reduction on closed terms

the strategy used by the canonicity argument. primitives first bring their
arguments to canonical trees, the only place where reduction goes under
constructors.
-/

namespace LambdaP.Full

variable (Sg : Signature)

/-- what a judgement of the reduction relation says. -/
inductive Mode where
  /-- one step. -/
  | step
  /-- evaluation of a term, or a spine, to a canonical tree. -/
  | deep

/-- one weak head step, and evaluation to canonical trees. -/
inductive Red : Mode → Tm → Tm → Prop where
  | beta {k A b a} : Red .step (.app k (.lam k A b) a) (b.inst a)
  | appFun {k f f' a} : Red .step f f' → Red .step (.app k f a) (.app k f' a)
  | zeta {k A a b} : Red .step (.letE k A a b) (b.inst a)
  | jRefl {A x P d y A' x'} : Red .step (.jElim A x P d y (.refl A' x')) d
  | jProof {A x P d y q q'} : Red .step q q' →
      Red .step (.jElim A x P d y q) (.jElim A x P d y q')
  | litBranch {P bs d v body} : bs.find v = some body →
      Red .step (.litCase P bs d (.lit v)) body
  | litFallback {P bs d v} : bs.find v = none → Red .step (.litCase P bs d (.lit v)) d
  | litScrutinee {P bs d s s'} : Red .step s s' →
      Red .step (.litCase P bs d s) (.litCase P bs d s')
  | prim {o a p a' out} : Sg.primitives o = some p → Red .deep a a' → p.lookup a' = some out →
      Red .step (.prim o a) out
  | unfold {g A body} : Sg.definitions g = some (A, body) → Red .step (.const g) body
  | iota {f F j M c C p ms hs ix p' a method} : Sg.families f = some F →
      F.members[j]? = some M → M.ctors[c]? = some C →
      hs.get (F.methodIndex j c) = some method →
      Red .step (.elim f j p ms hs ix (.con f j c p' a)) (elimReduct f F C p ms hs a method)
  | major {f j p ms hs ix s s'} : Red .step s s' →
      Red .step (.elim f j p ms hs ix s) (.elim f j p ms hs ix s')
  | split {f j p ms hs ix s} : Red .step (.split f j p ms hs ix s) (.elim f j p ms hs ix s)
  | call {g ks a} : Red .step (.call g ks a) (apps (.const g) ks a)
  -- canonical trees
  | deepStep {t u v} : Red .step t u → Red .deep u v → Red .deep t v
  | deepLit {v} : Red .deep (.lit v) (.lit v)
  | deepCon {f j c p a a'} : Red .deep a a' → Red .deep (.con f j c p a) (.con f j c p a')
  | deepNil : Red .deep .nil .nil
  | deepCons {h h' t t'} : Red .deep h h' → Red .deep t t' →
      Red .deep (.cons h t) (.cons h' t')

/-- terms which no rule reduces at the head. -/
def Tm.IsValue : Tm → Prop
  | .sort _ | .pi _ _ _ | .lam _ _ _ | .void | .id _ _ _ | .refl _ _ | .litTy | .lit _
  | .data _ _ _ _ | .con _ _ _ _ _ | .nil | .cons _ _ | .branch _ _ _ => True
  | _ => False

/-- a value takes no step. -/
theorem Red.value {m t u} (step : Red Sg m t u) : m = .step → ¬ t.IsValue := by
  intro same value
  subst same
  cases step <;> exact value.elim

/-- **reduction is deterministic**, and so is evaluation to canonical trees. -/
theorem Red.deterministic {m t u} (first : Red Sg m t u) :
    ∀ {v}, Red Sg m t v → u = v := by
  induction first <;> intro v second
  case beta =>
    cases second with
    | beta => rfl
    | appFun h => exact absurd trivial (Red.value Sg h rfl)
  case appFun h ih =>
    cases second with
    | beta => exact absurd trivial (Red.value Sg h rfl)
    | appFun h' => rw [ih h']
  case zeta => cases second; rfl
  case jRefl =>
    cases second with
    | jRefl => rfl
    | jProof h => exact absurd trivial (Red.value Sg h rfl)
  case jProof h ih =>
    cases second with
    | jRefl => exact absurd trivial (Red.value Sg h rfl)
    | jProof h' => rw [ih h']
  case litBranch found =>
    cases second with
    | litBranch found' => rw [found] at found'; cases found'; rfl
    | litFallback none => rw [found] at none; cases none
    | litScrutinee h => exact absurd trivial (Red.value Sg h rfl)
  case litFallback missing =>
    cases second with
    | litBranch found => rw [missing] at found; cases found
    | litFallback _ => rfl
    | litScrutinee h => exact absurd trivial (Red.value Sg h rfl)
  case litScrutinee h ih =>
    cases second with
    | litBranch _ => exact absurd trivial (Red.value Sg h rfl)
    | litFallback _ => exact absurd trivial (Red.value Sg h rfl)
    | litScrutinee h' => rw [ih h']
  case prim found _ entry ih =>
    cases second with
    | prim found' deep' entry' =>
        rw [found] at found'; cases found'
        have same := ih deep'
        subst same
        rw [entry] at entry'; cases entry'; rfl
  case unfold found =>
    cases second with
    | unfold found' => rw [found] at found'; cases found'; rfl
  case iota family member ctor method =>
    cases second with
    | iota family' member' ctor' method' =>
        rw [family] at family'; cases family'
        rw [member] at member'; cases member'
        rw [ctor] at ctor'; cases ctor'
        rw [method] at method'; cases method'
        rfl
    | major h => exact absurd trivial (Red.value Sg h rfl)
  case split => cases second; rfl
  case call => cases second; rfl
  case major h ih =>
    cases second with
    | iota _ _ _ _ => exact absurd trivial (Red.value Sg h rfl)
    | major h' => rw [ih h']
  case deepStep step _ ihStep ihDeep =>
    cases second with
    | deepStep step' deep' =>
        have same := ihStep step'
        subst same
        exact ihDeep deep'
    | deepLit => exact absurd trivial (Red.value Sg step rfl)
    | deepCon _ => exact absurd trivial (Red.value Sg step rfl)
    | deepNil => exact absurd trivial (Red.value Sg step rfl)
    | deepCons _ _ => exact absurd trivial (Red.value Sg step rfl)
  case deepLit =>
    cases second with
    | deepLit => rfl
    | deepStep step _ => exact absurd trivial (Red.value Sg step rfl)
  case deepCon _ ih =>
    cases second with
    | deepCon h => rw [ih h]
    | deepStep step _ => exact absurd trivial (Red.value Sg step rfl)
  case deepNil =>
    cases second with
    | deepNil => rfl
    | deepStep step _ => exact absurd trivial (Red.value Sg step rfl)
  case deepCons _ _ ihh iht =>
    cases second with
    | deepCons h t => rw [ihh h, iht t]
    | deepStep step _ => exact absurd trivial (Red.value Sg step rfl)

/-- reduction in any number of steps. -/
inductive Steps : Tm → Tm → Prop where
  | refl (t) : Steps t t
  | step {t u v} : Red Sg .step t u → Steps u v → Steps t v

/-- a call under a substitution takes one step to the application under the substitution. -/
theorem callStep {Sg g ks a} (fits : a.Fits ks) (σ : Sub) :
    Red Sg .step ((Tm.call g ks a).subst σ) ((apps (.const g) ks a).subst σ) := by
  rw [apps_subst σ _ fits.isSpine]
  exact .call

/-- two reductions to values from one term end at the same value. -/
theorem Steps.unique {t u v} (first : Steps Sg t u) (uv : u.IsValue) (vv : v.IsValue) :
    Steps Sg t v → u = v := by
  induction first with
  | refl t =>
      intro second
      cases second with
      | refl => rfl
      | step h _ => exact absurd uv (Red.value Sg h rfl)
  | step h _ ih =>
      intro second
      cases second with
      | refl => exact absurd vv (Red.value Sg h rfl)
      | step h' rest =>
          have same := h.deterministic Sg h'
          subst same
          exact ih uv rest

end LambdaP.Full
