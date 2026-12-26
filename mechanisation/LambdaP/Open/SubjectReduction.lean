/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Open.Heads
import LambdaP.Raw.Prefix
import LambdaP.Full.TreeOrder

/-!
# subject reduction, and the conservativity of later declarations

raw parallel reduction from a typed term is a typed equality. the parts reduce by the congruence
rules, and then at most one contraction is left. with raw confluence, two terms of one type which
have a common reduct are equal by the typed rules. so later declarations prove no new equality
between terms of a prefix.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {U S : Signature} {Γ Δ : Ctx} {t u A : Tm}

/-- every reduct of the subject of a judgement is equal to it. -/
def Stable (U : Signature) (Γ : Ctx) : Form → Prop
  | .typed t A => ∀ u, Par U t u → Judg U Γ (.equal t u A)
  | .fields s es b => ∀ u, Par U s u → Judg U Γ (.fieldsEqual s u es b)
  | _ => True

/-- continue an equality by a step from its right side. -/
theorem _root_.LambdaP.Full.Judg.andThen {v : Tm} (sig : Ordered U) (wf : Formed U Γ)
    (first : Judg U Γ (.equal t u A))
    (second : Judg U Γ (.typed u A) → Judg U Γ (.equal u v A)) : Judg U Γ (.equal t v A) :=
  .trans first (second (first.ends sig.checked wf).2.1)

/-- **parallel reduction of a typed subject is a typed equality.** -/
theorem _root_.LambdaP.Full.Judg.stable {J : Form} (d : Judg U Γ J) (sig : Ordered U) :
    Formed U Γ → Stable U Γ J := by
  induction d <;> intro wf <;> simp only [Stable] at * <;> try trivial
  case nil => intro u r; cases r; exact .nilEq
  case cons ih it =>
    intro u r
    cases r with
    | cons a s => exact .consEq (ih wf _ a) (it wf _ s)
  case var v => intro u r; cases r; exact .reflexive (.var v)
  case sort => intro u r; cases r; exact .reflexive .sort
  case void => intro u r; cases r; exact .reflexive .void
  case litTy => intro u r; cases r; exact .reflexive .litTy
  case lit => intro u r; cases r; exact .reflexive .lit
  case pi ty _ iha ihb =>
    intro u r
    cases r with
    | pi a b => exact .piCong (iha wf _ a) (ihb (.cons wf ty) _ b)
  case lam ty cod _ iha _ ihb =>
    intro u r
    cases r with
    | lam a b => exact .lamCong (iha wf _ a) cod (ihb (.cons wf ty) _ b)
  case app iha ihb =>
    intro u r
    cases r with
    | app f a => exact .appCong (iha wf _ f) (ihb wf _ a)
    | beta b a =>
      exact (Judg.appCong (iha wf _ (.lam (.rfl' _) b)) (ihb wf _ a)).andThen sig wf
        (Judg.betaStep sig wf)
  case letE ty _ _ iha ihx ihb =>
    intro u r
    cases r with
    | letE t a b => exact .letCong (iha wf _ t) (ihx wf _ a) (ihb (.cons wf ty) _ b)
    | zeta a b =>
      exact (Judg.letCong (iha wf _ (.rfl' _)) (ihx wf _ a) (ihb (.cons wf ty) _ b)).andThen sig wf
        Judg.zetaStep
  case abort iha ihb =>
    intro u r
    cases r with
    | abort a e => exact .abortCong (iha wf _ a) (ihb wf _ e)
  case id iha ihx ihy =>
    intro u r
    cases r with
    | id a x y => exact .idCong (iha wf _ a) (ihx wf _ x) (ihy wf _ y)
  case refl iha ihx =>
    intro u r
    cases r with
    | refl a x => exact .reflCong (iha wf _ a) (ihx wf _ x)
  case jElim iha ihx ihy ihq ihp ihd =>
    intro u r
    cases r with
    | jElim a x p d y q =>
      exact .jCong (iha wf _ a) (ihx wf _ x) (ihy wf _ y) (ihq wf _ q) (ihp wf _ p) (ihd wf _ d)
    | jRefl d =>
      exact (Judg.jCong (iha wf _ (.rfl' _)) (ihx wf _ (.rfl' _)) (ihy wf _ (.rfl' _))
        (ihq wf _ (.rfl' _)) (ihp wf _ (.rfl' _)) (ihd wf _ d)).andThen sig wf (Judg.jStep sig wf)
  case prim found args res ih _ =>
    intro u r
    cases r with
    | prim a => exact .primCong found (ih wf _ a) res
    | compute here entry _ =>
      exact Judg.tableStep sig wf here entry (.prim found args res)
  case const found ca cb ty d _ _ =>
    intro u r
    cases r with
    | const => exact .reflexive (.const found ca cb ty d)
    | unfold here _ => exact Judg.unfoldStep here (.const found ca cb ty d)
  case data found mem p ix targets params levels types uses ihp ihix _ _ _ =>
    intro u r
    cases r with
    | data a b =>
      exact .dataCong found mem (ihp wf _ a) (ihix wf _ b)
        (.data found mem p ix targets params levels types uses)
  case con found mem ctor _ _ ty ihp iha _ =>
    intro u r
    cases r with
    | con a b => exact .conCong found mem ctor (ihp wf _ a) (iha wf _ b) ty
  case elim found mem get _ _ _ _ _ ihp ihms ihhs ihix ihs =>
    intro u r
    cases r with
    | elim a b c d e =>
      exact .elimCong found mem get (ihp wf _ a) (ihms wf _ b) (ihhs wf _ c) (ihix wf _ d)
        (ihs wf _ e)
    | iota here mem' ctor _ _ _ a b c e get' =>
      exact (Judg.elimCong found mem get (ihp wf _ a) (ihms wf _ b) (ihhs wf _ c)
        (ihix wf _ (.rfl' _)) (ihs wf _ (.con (.rfl' _) e))).andThen sig wf
          (Judg.iotaStep sig wf here mem' ctor get')
  case split found mem get dp dms dhs dix ds ihp ihms ihhs ihix ihs =>
    intro u r
    cases r with
    | split a b c d e =>
      exact .splitCong found mem get (ihp wf _ a) (ihms wf _ b) (ihhs wf _ c) (ihix wf _ d)
        (ihs wf _ e)
    | splitElim a b c d e =>
      exact .trans (.splitElim (.split found mem get dp dms dhs dix ds)
        (.elim found mem get dp dms dhs dix ds))
        (.elimCong found mem get (ihp wf _ a) (ihms wf _ b) (ihhs wf _ c) (ihix wf _ d)
          (ihs wf _ e))
  case call op fits app ih =>
    intro u r
    cases r with
    | call h => exact .callCong op fits (h.fits fits) (ih wf _ (h.apps fits.isSpine _ (.const _)))
    | callApps _ h =>
      exact .trans (.callApps op fits app) (ih wf _ (h.apps fits.isSpine _ (.const _)))
  case conv e ih _ => exact fun u r => .convEq (ih wf u r) e
  case litCase table _ _ _ _ ihp ihb ihd ihs =>
    intro u r
    have split : ∀ {P' bs' d' s'}, Par U _ P' → bs'.IsBranches → _ →
        (∀ v b b', _ → bs'.find v = some b' → Par U b b') → Par U _ d' →
        Par U _ s' → Judg U _ (.equal _ (.litCase P' bs' d' s') _) :=
      fun p other same each d s => Judg.litCaseCong table other (ihp wf _ p) same
        (fun v b b' e e' => ihb v b e wf _ (each v b b' e e'))
        (fun v e => ihd v e wf _ d) (ihs wf _ s)
    cases r with
    | litCase p b d s =>
      obtain ⟨other, same⟩ := b.find table
      exact split p other (fun v => (same v).1) (fun v => (same v).2) d s
    | table p _ other same each d s => exact split p other same each d s
    | litBranch _ found b =>
      refine .trans (Judg.branchStep table found ?_) (ihb _ _ found wf _ b)
      exact .litCase table ‹_› ‹_› ‹_› ‹_›
    | litFallback _ found b =>
      refine .trans (Judg.defaultStep table found ?_) (ihd _ found wf _ b)
      exact .litCase table ‹_› ‹_› ‹_› ‹_›

/-- **subject reduction**: many raw steps from a typed term are a typed equality. -/
theorem _root_.LambdaP.Full.Judg.subject (d : Judg U Γ (.typed t A)) (sig : Ordered U)
    (wf : Formed U Γ) (r : Pars U t u) : Judg U Γ (.equal t u A) := by
  induction r with
  | refl => exact .reflexive d
  | step one _ ih =>
    exact (d.stable sig wf _ one).andThen sig wf ih

/-- **typed terms with a common raw reduct are equal** by the typed rules. -/
theorem _root_.LambdaP.Full.Conv.typed (h : Conv U t u) (sig : Ordered U) (wf : Formed U Γ)
    (dt : Judg U Γ (.typed t A)) (du : Judg U Γ (.typed u A)) : Judg U Γ (.equal t u A) := by
  obtain ⟨_, a, b⟩ := h
  exact .trans (dt.subject sig wf a) (.symm (du.subject sig wf b))

/-- **later declarations prove no new equality** between terms of a prefix, in any context. -/
theorem _root_.LambdaP.Full.Judg.reflectTerms {B : Tm} (eq : Judg S Δ (.equal t u B))
    (sig : Ordered U) (ext : Extends U S) (wf : Formed U Γ) (dt : Judg U Γ (.typed t A))
    (du : Judg U Γ (.typed u A)) : Judg U Γ (.equal t u A) :=
  (eq.reflectRaw sig ext dt du).typed sig wf dt du

/-- a tuple keeps its type when the base changes to an equal one. -/
theorem _root_.LambdaP.Full.Judg.rebase {s : Tm} {es : List Entry} {σ τ : Sub}
    (d : Judg U Γ (.fields s es σ)) (sig : Ordered U) (wf : Formed U Γ) (valid : Valid U Δ es)
    (sub : SubTyped U σ Δ Γ) (eq : SubEqual U σ τ Δ Γ) : Judg U Γ (.fields s es τ) :=
  (d.fields_refl.presupposition sig.checked wf).2 valid sub eq

/-- **later declarations prove no new equality between tuples** along a telescope of the prefix. -/
theorem _root_.LambdaP.Full.Judg.reflectFields (sig : Ordered U) (ext : Extends U S)
    (wf : Formed U Γ) {Θ : Ctx} : ∀ (es : List Entry) {Δ : Ctx} {σ θ : Sub} {s t : Tm},
    Valid U Δ es → SubTyped U σ Δ Γ → Judg U Γ (.fields s es σ) → Judg U Γ (.fields t es σ) →
    Judg S Θ (.fieldsEqual s t es θ) → Judg U Γ (.fieldsEqual s t es σ) := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ _ _ _ eq; cases eq; exact .nilEq
  | cons e es ih =>
    intro Δ σ θ s t valid sub ds dt eq
    cases valid with
    | cons head tail =>
      cases ds with
      | cons a s =>
        cases dt with
        | cons b t =>
          cases eq with
          | consEq ab st =>
            have here := Judg.reflectTerms ab sig ext wf a b
            refine .consEq here ?_
            obtain ⟨k, T, binds⟩ := e
            cases binds with
            | false => exact ih tail sub s t st
            | true =>
              exact ih tail (sub.cons a) s
                (t.rebase sig wf tail (sub.cons b) (sub.refl.cons (.symm here))) st

/-- **every ordered prefix reflects the index equalities of its extensions.** there is no condition
on the tables, on the families, or on their order. -/
theorem _root_.LambdaP.Full.Ordered.reflects (sig : Ordered U) (ext : Extends U S) :
    ReflectsIndices U S := by
  intro f F j M p ix iy found mem dp dx dy eq
  have check := sig.checked.family found
  have sub : SubTyped U (p.spineSub blank) F.params.reverse [] := dp.arguments
  exact Judg.reflectFields sig ext .nil _ (check.indices (List.mem_of_getElem? mem)) sub dx dy eq

end LambdaP.Full.Open
