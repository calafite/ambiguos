/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Conversions

/-!
# presupposition for typing and typed equality
-/

namespace LambdaP.Full

/-- the information implied by each judgement. an equality of spines
supplies the right spine over every equal base of the telescope. -/
def Presupposed (S : Signature) (Γ : Ctx) : Form → Prop
  | .typed _ A => IsType S Γ A
  | .equal t u A => Judg S Γ (.typed t A) ∧ Judg S Γ (.typed u A) ∧ IsType S Γ A
  | .fields .. => True
  | .fieldsEqual a b es σ => Sides S Γ a b es σ

variable {S : Signature} {Γ : Ctx}

/-- the type of a primitive result is obtained by the argument substitution. -/
theorem Judg.result_type {args a B i} (fields : Judg S Γ (.fields a (bound args) blank))
    (d : Judg S args.reverse (.typed B (.sort i))) :
    IsType S Γ (B.instSpine a) := ⟨i, d.subst fields.arguments⟩

/-- simultaneous presupposition over all rules, with declaration checks
provided by the signature. -/
theorem Judg.presupposition {J} (d : Judg S Γ J) (tables : CheckedTables S) :
    Formed S Γ → Presupposed S Γ J := by
  induction d <;> intro wf <;> simp only [Presupposed] at *
  case nilEq => exact .nil
  case consEq e _ a rest => exact .cons e (a wf).1 (a wf).2.1 (rest wf)
  case var v => exact wf.lookup v
  case sort => exact ⟨_, .sort⟩
  case pi => exact ⟨_, .sort⟩
  case lam a b _ _ _ _ => exact ⟨_, .pi a b⟩
  case app _ a fn _ =>
    obtain ⟨_, ty⟩ := fn wf
    exact ty.pi_parts.2.inst a
  case letE A a _ _ _ body => exact (body (.cons wf A)).inst a
  case void => exact ⟨_, .sort⟩
  case abort A _ _ _ => exact ⟨_, A⟩
  case id => exact ⟨_, .sort⟩
  case refl A x _ _ => exact ⟨_, .id A x x⟩
  case jElim _ _ y q p _ _ _ _ _ _ _ =>
    exact ⟨_, .app (p.j_first y) q⟩
  case litTy => exact ⟨_, .sort⟩
  case lit => exact ⟨_, .litTy⟩
  case prim _ a t _ _ => exact a.result_type t
  case const _ _ _ A _ _ _ => exact ⟨_, A.inContext⟩
  case data => exact ⟨_, .sort⟩
  case con _ _ _ _ _ ty _ _ _ => exact ⟨_, ty⟩
  case elim _ mem get p ms _ ix s _ _ _ _ _ =>
    exact ⟨_, Judg.motive_result mem get p ms ix s⟩
  case split _ mem get p ms _ ix s _ _ _ _ _ =>
    exact ⟨_, Judg.motive_result mem get p ms ix s⟩
  case conv _ _ _ eq => exact ⟨_, (eq wf).2.1⟩
  case reflexive t ih => exact ⟨t, t, ih wf⟩
  case symm _ ih => exact ⟨(ih wf).2.1, (ih wf).1, (ih wf).2.2⟩
  case trans _ _ first second => exact ⟨(first wf).1, (second wf).2.1, (first wf).2.2⟩
  case convEq _ eq ih ty =>
    exact ⟨.conv (ih wf).1 eq, .conv (ih wf).2.1 eq, ⟨_, (ty wf).2.1⟩⟩
  case piCong eq _ dom cod =>
    obtain ⟨a, a', _⟩ := dom wf
    obtain ⟨b, b', _⟩ := cod (.cons wf a)
    exact ⟨.pi a b, .pi a' (Judg.convertHead eq b'), ⟨_, .sort⟩⟩
  case lamCong eq B _ dom _ bodies =>
    obtain ⟨a, a', _⟩ := dom wf
    obtain ⟨b, b', _⟩ := bodies (.cons wf a)
    exact ⟨.lam a B b, .conv (.lam a' (Judg.convertHead eq B) (Judg.convertHead eq b'))
      (.symm (.piCong eq (.reflexive B))), ⟨_, .pi a B⟩⟩
  case appCong _ eq funs args =>
    obtain ⟨f, f', _, ty⟩ := funs wf
    obtain ⟨a, a', _⟩ := args wf
    obtain ⟨_, result⟩ := ty.pi_parts.2.instEq a eq
    exact ⟨.app f a, .conv (.app f' a') (.symm result), ty.pi_parts.2.inst a⟩
  case letCong eA ea _ types args bodies =>
    obtain ⟨A, A', _⟩ := types wf
    obtain ⟨a, a', _⟩ := args wf
    obtain ⟨b, b', B⟩ := bodies (.cons wf A)
    obtain ⟨_, result⟩ := B.instEq a ea
    exact ⟨.letE A a b, .conv (.letE A' (.conv a' eA) (Judg.convertHead eA b')) (.symm result),
      B.inst a⟩
  case abortCong eq _ types proofs =>
    obtain ⟨A, A', _⟩ := types wf
    obtain ⟨e, e', _⟩ := proofs wf
    exact ⟨.abort A e, .conv (.abort A' e') (.symm eq), ⟨_, A⟩⟩
  case idCong eA _ _ types xs ys =>
    obtain ⟨A, A', _⟩ := types wf
    obtain ⟨x, x', _⟩ := xs wf
    obtain ⟨y, y', _⟩ := ys wf
    exact ⟨.id A x y, .id A' (.conv x' eA) (.conv y' eA), ⟨_, .sort⟩⟩
  case reflCong eA ex types xs =>
    obtain ⟨A, A', _⟩ := types wf
    obtain ⟨x, x', _⟩ := xs wf
    exact ⟨.refl A x, .conv (.refl A' (.conv x' eA)) (.symm (.idCong eA ex ex)),
      ⟨_, .id A x x⟩⟩
  case jCong eA ex ey eq ep _ types xs ys qs ps ds =>
    obtain ⟨A, A', _⟩ := types wf
    obtain ⟨x, x', _⟩ := xs wf
    obtain ⟨y, y', _⟩ := ys wf
    obtain ⟨q, q', _⟩ := qs wf
    obtain ⟨p, p', _⟩ := ps wf
    obtain ⟨d, d', _⟩ := ds wf
    exact ⟨.jElim A x y q p d, Judg.j_right eA ex ey eq ep A' x' y' q' p' d',
      ⟨_, .app (p.j_first y) q⟩⟩
  case primCong found eq result args _ =>
    obtain ⟨a, right⟩ := args wf
    have valid := Valid.bound (Δ := []) (fun before t after e => by
      rw [List.append_nil]; exact tables.arguments found before t after e)
    have a' := right (τ := blank) valid .empty .empty
    have conv := result.functional a.arguments eq.argumentsEq
    exact ⟨.prim found a result, .conv (.prim found a' result) (.symm conv), a.result_type result⟩
  case dataCong found mem ep _ ty params indices _ =>
    have check := tables.family found
    have p' := (params wf).2 (τ := blank) check.params .empty .empty
    have ix' := (indices wf).2 (check.indices (List.mem_of_getElem? mem))
      (params wf).1.arguments ep.argumentsEq
    exact ⟨ty, check.form found mem p' ix', ⟨_, .sort⟩⟩
  case conCong found mem ctor ep ea ty params fields _ =>
    exact ⟨.con found mem ctor (params wf).1 (fields wf).1 ty,
      (tables.family found).con_right found mem ctor ep ea ty (params wf) (fields wf), ⟨_, ty⟩⟩
  case elimCong found mem get ep em _ ei es params motives methods indices major =>
    have p := params wf
    have ms := motives wf
    have hs := methods wf
    have ix := indices wf
    obtain ⟨s, s', _⟩ := major wf
    exact ⟨.elim found mem get p.1 ms.1 hs.1 ix.1 s,
      ((tables.family found).elim_right found mem get ep em ei es p ms hs ix s').1,
      ⟨_, Judg.motive_result mem get p.1 ms.1 ix.1 s⟩⟩
  case splitCong found mem get ep em _ ei es params motives methods indices major =>
    have p := params wf
    have ms := motives wf
    have hs := methods wf
    have ix := indices wf
    obtain ⟨s, s', _⟩ := major wf
    exact ⟨.split found mem get p.1 ms.1 hs.1 ix.1 s,
      ((tables.family found).elim_right found mem get ep em ei es p ms hs ix s').2,
      ⟨_, Judg.motive_result mem get p.1 ms.1 ix.1 s⟩⟩
  case beta A B b a _ _ _ _ =>
    exact ⟨.app (.lam A B b) a, b.subst a.single, IsType.inst ⟨_, B⟩ a⟩
  case zeta A a b _ _ body =>
    exact ⟨.letE A a b, b.subst a.single, (body (.cons wf A)).inst a⟩
  case jRefl a b ty _ => exact ⟨a, b, ty wf⟩
  case splitElim a b ty _ => exact ⟨a, b, ty wf⟩
  case call _ _ _ ih => exact ih wf
  case callCong op fits fits' _ ih =>
    obtain ⟨left, right, ty⟩ := ih wf
    exact ⟨.call op fits left, .call op fits' right, ty⟩
  case callApps op fits a ih => exact ⟨.call op fits a, a, ih wf⟩
  case litCaseBranch _ a _ b ty _ => exact ⟨a, b, ty wf⟩
  case litCaseFallback _ a _ b ty _ => exact ⟨a, b, ty wf⟩
  case primCompute found _ _ _ _ a result out _ _ ty =>
    exact ⟨.prim found a result, out, ty wf⟩
  case unfold found cA cb A b _ _ => exact ⟨.const found cA cb A b, b.inContext, ⟨_, A.inContext⟩⟩
  case iota _ _ _ _ _ _ a b ty _ => exact ⟨a, b, ty wf⟩
  case litCase _ p _ _ s _ _ _ _ => exact ⟨_, .app p s⟩
  case litCaseCong left right ep same _ _ es motives branches fallback scrutinees =>
    obtain ⟨p, p', _⟩ := motives wf
    obtain ⟨s, s', _⟩ := scrutinees wf
    have sides := Judg.literal_sides left right ep same
      (fun v a b e e' => ⟨(branches v a b e e' wf).1, (branches v a b e e' wf).2.1⟩)
      (fun v e => ⟨(fallback v e wf).1, (fallback v e wf).2.1⟩) es p p' s s'
    exact ⟨sides.1, sides.2, ⟨_, .app p s⟩⟩

/-- the type of every typed term is a type. -/
theorem Judg.regular {t A} (d : Judg S Γ (.typed t A)) (sig : Ordered S) (wf : Formed S Γ) :
    IsType S Γ A := d.presupposition sig.checked wf

/-- both sides of every typed equality inhabit its stated type. -/
theorem Judg.endpoints {t u A} (d : Judg S Γ (.equal t u A)) (sig : Ordered S)
    (wf : Formed S Γ) : Judg S Γ (.typed t A) ∧ Judg S Γ (.typed u A) ∧ IsType S Γ A :=
  d.presupposition sig.checked wf

end LambdaP.Full
