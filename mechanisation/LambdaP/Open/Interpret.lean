/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Open.Operations

/-!
# induction over pure judgements

the prefix and the signature of the closed model may differ. this permits
the declaration induction to use a prefix derivation in the final model.
-/

set_option autoImplicit false

namespace LambdaP.Full.Open

variable {U : Signature} {S : Place} {Γ : Ctx} {J : Form}

/-- interpret all four judgements using the operations of the prefix. -/
theorem _root_.LambdaP.Full.Judg.meaning (d : Judg U Γ J) (sig : Ground S)
    (ext : Extends U S) (ops : Operations U S) : Interpreted S Γ J := by
  induction d <;> simp only [Interpreted] at * <;> intro ρ σ τ l r
  case nil => exact .nil
  case nilEq => exact .nil
  case cons e es b _ _ a s => exact LinkedFields.cons (e := e) (b := b) a s l r
  case consEq e es b _ _ a s => exact LinkedFields.cons (e := e) (b := b) a s l r
  case var v => exact Env.variable l r v
  case sort => exact Linked.sort l r
  case void => exact Linked.void l r
  case litTy => exact Linked.litTy l r
  case lit => exact Linked.lit l r
  case pi A B a b =>
    exact Linked.pi sig ⟨_, A.extend ext⟩ (.reflexive (.pi (A.extend ext) (B.extend ext))) a b l r
  case lam A B d a b body =>
    exact Linked.lam sig (A.extend ext) (B.extend ext) (d.extend ext)
      (.reflexive (.lam (A.extend ext) (B.extend ext) (d.extend ext))) a b body l r
  case app _ _ f a => exact f.app a l r
  case letE A a b ty arg body =>
    exact Linked.letE sig (A.extend ext) (a.extend ext) (b.extend ext)
      (.reflexive (.letE (A.extend ext) (a.extend ext) (b.extend ext))) ty arg body l r
  case abort a e ty _ => exact Linked.abort sig (.reflexive (.abort (a.extend ext) (e.extend ext))) ty l r
  case id A x y a p q =>
    exact Linked.identity sig (.reflexive (.id (A.extend ext) (x.extend ext) (y.extend ext))) a p q l r
  case refl A x a p =>
    exact Linked.refl sig a p (.reflexive (.refl (A.extend ext) (x.extend ext))) l r
  case jElim A x y q m d a _ b proof motive base =>
    exact Linked.jElim sig (.reflexive ((Judg.jElim A x y q m d).extend ext))
      a b proof motive base l r
  case prim found args ty a _ =>
    exact TableModel.openCall (ops.primitive found) sig args.isSpine
      (.reflexive ((Judg.prim found args ty).extend ext)) a l r
  case const g ca cb A d _ b =>
    exact Linked.left (Linked.unfold sig (ext.definitions g) ca cb (A.extend ext) (d.extend ext) b) l r
  case data level f m p ix valid pars small types uses params indices _ _ _ =>
    exact (ops.family f).form m
      (.reflexive ((Judg.data (level := level) f m p ix valid pars small types uses).extend ext))
      params indices l r
  case con f m c p a t params args _ =>
    exact (ops.family f).node m c (.reflexive ((Judg.con f m c p a t).extend ext))
      params args l r
  case elim f m g p ms hs ix s params motives methods indices major =>
    exact (ops.family f).eliminate m g (.reflexive ((Judg.elim f m g p ms hs ix s).extend ext))
      params motives methods indices major l r
  case split f m g p ms hs ix s params motives methods indices major =>
    have d := Judg.elim f m g p ms hs ix s
    have c := Judg.split f m g p ms hs ix s
    exact Linked.stepBoth sig (.reflexive (c.extend ext)) ((Judg.splitElim c d).extend ext)
      ((ops.family f).eliminate m g (.reflexive (d.extend ext)) params motives methods indices major)
      (fun _ => .split) (fun _ => .split) l r
  case conv _ _ a b => exact a.convert b l r
  case reflexive _ a => exact a l r
  case symm _ a => exact a.symm l r
  case trans _ _ a b => exact a.trans b l r
  case convEq _ _ a b => exact a.convert b l r
  case piCong A B a b =>
    exact Linked.pi sig ⟨_, ((A.extend ext).ends sig.tables l.formed).1⟩
      ((Judg.piCong A B).extend ext) a b l r
  case lamCong A B d a b body =>
    have ty := ((A.extend ext).ends sig.tables l.formed).1
    exact Linked.lam sig ty (B.extend ext) ((d.extend ext).ends sig.tables (.cons l.formed ty)).1
      ((Judg.lamCong A B d).extend ext) a.left b body l r
  case appCong _ _ f a => exact f.app a l r
  case letCong A a b ty arg body =>
    have d := ((A.extend ext).ends sig.tables l.formed).1
    exact Linked.letE sig d ((a.extend ext).ends sig.tables l.formed).1
      ((b.extend ext).ends sig.tables (.cons l.formed d)).1
      ((Judg.letCong A a b).extend ext) ty.left arg body l r
  case abortCong a e ty _ => exact Linked.abort sig ((Judg.abortCong a e).extend ext) ty.left l r
  case idCong A x y a p q => exact Linked.identity sig ((Judg.idCong A x y).extend ext) a p q l r
  case reflCong A x a p => exact Linked.refl sig a.left p.left ((Judg.reflCong A x).extend ext) l r
  case jCong A x y q m d a _ b proof motive base =>
    exact Linked.jElim sig ((Judg.jCong A x y q m d).extend ext) a.left b.left proof motive.left base l r
  case primCong found args ty a _ =>
    exact TableModel.openCall (ops.primitive found) sig (args.spine.2 _ _ _ _ rfl).1
      ((Judg.primCong found args ty).extend ext) a l r
  case dataCong f m p ix t params indices _ =>
    exact (ops.family f).form m ((Judg.dataCong f m p ix t).extend ext) params indices l r
  case conCong f m c p a t params args _ =>
    exact (ops.family f).node m c ((Judg.conCong f m c p a t).extend ext) params args l r
  case elimCong f m g p ms hs ix s params motives methods indices major =>
    exact (ops.family f).eliminate m g ((Judg.elimCong f m g p ms hs ix s).extend ext)
      params motives methods indices major l r
  case splitCong f m g p ms hs ix s params motives methods indices major =>
    have d := (Judg.elimCong f m g p ms hs ix s).extend ext
    have c := (Judg.splitCong f m g p ms hs ix s).extend ext
    exact Linked.stepBoth sig c (.splitElim (c.ends sig.tables l.formed).1 (d.ends sig.tables l.formed).1)
      ((ops.family f).eliminate m g d params motives methods indices major)
      (fun _ => .split) (fun _ => .split) l r
  case splitElim a b _ body =>
    exact Linked.compute sig ((Judg.splitElim a b).extend ext) body (fun _ => .split) l r
  case call op fits a app =>
    have eq := (Judg.callApps op fits a).extend ext
    exact Linked.stepBoth sig (.reflexive ((Judg.call op fits a).extend ext)) eq app
      (callStep fits) (callStep fits) l r
  case callCong op fits fits' a app =>
    have eq := a.extend ext
    exact Linked.stepBoth sig (.callCong (ext.operations op) fits fits' eq)
      (.callApps (ext.operations op) fits (eq.ends sig.tables l.formed).1) app
      (callStep fits) (callStep fits') l r
  case callApps op fits a app =>
    exact Linked.compute sig ((Judg.callApps op fits a).extend ext) app (callStep fits) l r
  case beta A B b a ty _ body arg =>
    exact Linked.beta sig (A.extend ext) (B.extend ext) (b.extend ext) (a.extend ext)
      ty arg body l r
  case zeta A a b ty arg body =>
    exact Linked.zeta sig (A.extend ext) (a.extend ext) (b.extend ext) ty arg body l r
  case jRefl a b _ body =>
    exact Linked.compute sig ((Judg.jRefl a b).extend ext) body (fun _ => .jRefl) l r
  case litCaseBranch bs a e b _ body =>
    refine Linked.compute sig ((Judg.litCaseBranch bs a e b).extend ext) body ?_ l r
    intro θ
    apply Red.litBranch
    rw [find_subst _ _ bs, e]; rfl
  case litCaseFallback bs a e b _ body =>
    refine Linked.compute sig ((Judg.litCaseFallback bs a e b).extend ext) body ?_ l r
    intro θ
    apply Red.litFallback
    rw [find_subst _ _ bs, e]; rfl
  case primCompute found entry ca cb shape args ty out _ _ body =>
    exact Linked.compute sig ((Judg.primCompute found entry ca cb shape args ty out).extend ext)
      body (Primitive.step (ext.primitives found) entry ca cb) l r
  case unfold g ca cb A d _ b =>
    exact Linked.unfold sig (ext.definitions g) ca cb (A.extend ext) (d.extend ext) b l r
  case iota f m c g p s a b _ body =>
    refine Linked.compute sig ((Judg.iota f m c g p s a b).extend ext) body ?_ l r
    intro θ
    rw [elimReduct_subst _ _ _ _ _ _ _ _ _ p s]
    exact .iota (ext.families f) m c (get_subst _ _ _ _ g)
  case litCase bs m b d s motive branches fallback scr =>
    refine Linked.litCase sig bs bs (.reflexive ((Judg.litCase bs m b d s).extend ext))
      motive ?_ scr l r
    intro v ρ σ τ u w
    unfold Tm.atLiteral
    cases e : Tm.find _ v with
    | some t => exact branches v t e u w
    | none => exact fallback v e u w
  case litCaseCong bs bs' m same b d s motive branches fallback scr =>
    exact Linked.litCase sig bs bs' ((Judg.litCaseCong bs bs' m same b d s).extend ext)
      motive.left (Linked.selection same branches fallback) scr l r

end LambdaP.Full.Open
