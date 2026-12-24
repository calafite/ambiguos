/-
author: Walter Linhares
created: 2026-12-23
modified: 2026-12-24
-/

import LambdaP.Full.Signature

/-!
# typing and typed conversion

one inductive over four judgement forms, so each metatheorem is one induction.
rules which mention a declaration take the well-formedness of the part they use
as premises: this is admissible for a well-formed signature and makes the
declaration available to the induction.
-/

namespace LambdaP.Full

/-- typing contexts, the innermost variable first. -/
abbrev Ctx := List Tm

/-- the type of a variable, moved into the whole context. -/
inductive Lookup : Ctx → Nat → Tm → Prop where
  | here {Γ A} : Lookup (A :: Γ) 0 A.shift
  | there {Γ n A B} : Lookup Γ n A → Lookup (B :: Γ) (n + 1) A.shift

/-- the judgement forms. -/
inductive Form where
  | typed (term type : Tm)
  | equal (left right type : Tm)
  | fields (spine : Tm) (tele : List Entry) (base : Sub)
  | fieldsEqual (left right : Tm) (tele : List Entry) (base : Sub)

/-- the type of an ordinary argument. -/
def Arg.ordinary? : Arg → Option Tm
  | .ordinary _ t => some t
  | .recursive _ _ _ _ => none

/-- the number of ordinary arguments. -/
def ordinals (args : List Arg) : Nat := (args.filterMap Arg.ordinary?).length

/-- the context of an argument: the parameters and the ordinary arguments
before it, innermost first. -/
def argContext (F : Family) (before : List Arg) : Ctx :=
  (before.filterMap Arg.ordinary?).reverse ++ F.params.reverse

/-- the types which a declaration mentions below its parameters, each with its
closed telescope over them. parameter types may live above the level of the family. -/
inductive Declared (F : Family) : List Tm → Tm → Prop where
  | index {M before t after} : M ∈ F.members → M.indices = before ++ t :: after →
      Declared F before t
  | ordinary {M C before k t after} : M ∈ F.members → C ∈ M.ctors →
      C.args = before ++ .ordinary k t :: after →
      Declared F (before.filterMap Arg.ordinary?) t
  | domain {M C before k tele member indices after earlier d later} : M ∈ F.members →
      C ∈ M.ctors → C.args = before ++ .recursive k tele member indices :: after →
      tele = earlier ++ d :: later →
      Declared F (before.filterMap Arg.ordinary? ++ earlier.map Prod.snd) d.2

/-- every recursive occurrence names a member of this block. -/
def Family.Targets (F : Family) : Prop :=
  ∀ M ∈ F.members, ∀ C ∈ M.ctors, ∀ k tele j ix,
    Arg.recursive k tele j ix ∈ C.args → j < F.members.length

/-- the two places where the declaration must supply well typed indices. -/
inductive IndexUse (F : Family) : List Tm → Member → Tm → Prop where
  | child {M C before k tele j ix after N} : M ∈ F.members → C ∈ M.ctors →
      C.args = before ++ .recursive k tele j ix :: after → F.members[j]? = some N →
      IndexUse F (before.filterMap Arg.ordinary? ++ tele.map Prod.snd) N ix
  | result {M C} : M ∈ F.members → C ∈ M.ctors →
      IndexUse F (C.args.filterMap Arg.ordinary?) M C.result

/-- the parameters in scope under the local telescope of a declaration. -/
def Family.base (F : Family) (Δ : List Tm) : Sub :=
  (varSpine F.params.length Δ.length).spineSub blank

variable (Sg : Signature)

/-- the typing and conversion judgements. -/
inductive Judg : Ctx → Form → Prop where
  -- spines
  | nil {Γ base} : Judg Γ (.fields .nil [] base)
  | cons {Γ a s e es base} : Judg Γ (.typed a (e.type.subst base)) →
      Judg Γ (.fields s es (if e.binds then Sub.cons a base else base)) →
      Judg Γ (.fields (.cons a s) (e :: es) base)
  | nilEq {Γ base} : Judg Γ (.fieldsEqual .nil .nil [] base)
  | consEq {Γ a a' s s' e es base} : Judg Γ (.equal a a' (e.type.subst base)) →
      Judg Γ (.fieldsEqual s s' es (if e.binds then Sub.cons a base else base)) →
      Judg Γ (.fieldsEqual (.cons a s) (.cons a' s') (e :: es) base)
  -- core typing
  | var {Γ n A} : Lookup Γ n A → Judg Γ (.typed (.var n) A)
  | sort {Γ i} : Judg Γ (.typed (.sort i) (.sort (i + 1)))
  | pi {Γ k A B i j} : Judg Γ (.typed A (.sort i)) → Judg (A :: Γ) (.typed B (.sort j)) →
      Judg Γ (.typed (.pi k A B) (.sort (max i j)))
  | lam {Γ k A b B i j} : Judg Γ (.typed A (.sort i)) → Judg (A :: Γ) (.typed B (.sort j)) →
      Judg (A :: Γ) (.typed b B) → Judg Γ (.typed (.lam k A b) (.pi k A B))
  | app {Γ k f a A B} : Judg Γ (.typed f (.pi k A B)) → Judg Γ (.typed a A) →
      Judg Γ (.typed (.app k f a) (B.inst a))
  | letE {Γ k A a b B i} : Judg Γ (.typed A (.sort i)) → Judg Γ (.typed a A) →
      Judg (A :: Γ) (.typed b B) → Judg Γ (.typed (.letE k A a b) (B.inst a))
  | void {Γ} : Judg Γ (.typed .void (.sort 0))
  | abort {Γ A e i} : Judg Γ (.typed A (.sort i)) → Judg Γ (.typed e .void) →
      Judg Γ (.typed (.abort A e) A)
  | id {Γ A x y i} : Judg Γ (.typed A (.sort i)) → Judg Γ (.typed x A) →
      Judg Γ (.typed y A) → Judg Γ (.typed (.id A x y) (.sort i))
  | refl {Γ A x i} : Judg Γ (.typed A (.sort i)) → Judg Γ (.typed x A) →
      Judg Γ (.typed (.refl A x) (.id A x x))
  | jElim {Γ A x P d y q i j} : Judg Γ (.typed A (.sort i)) → Judg Γ (.typed x A) →
      Judg Γ (.typed y A) → Judg Γ (.typed q (.id A x y)) →
      Judg Γ (.typed P (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))) →
      Judg Γ (.typed d (.app true (.app true P x) (.refl A x))) →
      Judg Γ (.typed (.jElim A x P d y q) (.app true (.app true P y) q))
  -- literals
  | litTy {Γ} : Judg Γ (.typed .litTy (.sort 0))
  | lit {Γ v} : Judg Γ (.typed (.lit v) .litTy)
  -- primitives
  | prim {Γ o p a i} : Sg.primitives o = some p →
      Judg Γ (.fields a (bound p.args) blank) → Judg p.args.reverse (.typed p.result (.sort i)) →
      Judg Γ (.typed (.prim o a) (p.result.instSpine a))
  -- definitions
  | const {Γ g A body i} : Sg.definitions g = some (A, body) → A.Scoped 0 → body.Scoped 0 →
      Judg [] (.typed A (.sort i)) →
      Judg [] (.typed body A) → Judg Γ (.typed (.const g) A)
  -- families. the premises type only what precedes the family: a recursive
  -- field is checked through its domains and indices, never as a whole.
  | data {Γ f F j M p ix} {level : Ctx → Tm → Nat} :
      Sg.families f = some F → F.members[j]? = some M →
      Judg Γ (.fields p (bound F.params) blank) →
      Judg Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
      F.Targets →
      (∀ before t after, F.params = before ++ t :: after →
        Judg before.reverse (.typed t (.sort (level before.reverse t)))) →
      (∀ Δ t, Declared F Δ t → level (Δ.reverse ++ F.params.reverse) t ≤ F.level) →
      (∀ Δ t, Declared F Δ t → Judg (Δ.reverse ++ F.params.reverse)
        (.typed t (.sort (level (Δ.reverse ++ F.params.reverse) t)))) →
      (∀ Δ N is, IndexUse F Δ N is → Judg (Δ.reverse ++ F.params.reverse)
        (.fields is (bound N.indices) (F.base Δ))) →
      Judg Γ (.typed (.data f j p ix) (.sort F.level))
  | con {Γ f F j M c C p a} : Sg.families f = some F → F.members[j]? = some M →
      M.ctors[c]? = some C →
      Judg Γ (.fields p (bound F.params) blank) →
      Judg Γ (.fields a (entries f F.params.length 0 C.args) (p.spineSub blank)) →
      Judg Γ (.typed (.data f j p (resultIndices f F C p a)) (.sort F.level)) →
      Judg Γ (.typed (.con f j c p a) (.data f j p (resultIndices f F C p a)))
  | elim {Γ f F j M p ms hs ix s l motive} : Sg.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judg Γ (.fields p (bound F.params) blank) →
      Judg Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judg Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judg Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
      Judg Γ (.typed s (.data f j p ix)) →
      Judg Γ (.typed (.elim f j p ms hs ix s) (.app true (apps motive [] ix) s))
  -- conversion of types
  | conv {Γ t A B i} : Judg Γ (.typed t A) → Judg Γ (.equal A B (.sort i)) →
      Judg Γ (.typed t B)
  -- equivalence
  | reflexive {Γ t A} : Judg Γ (.typed t A) → Judg Γ (.equal t t A)
  | symm {Γ t u A} : Judg Γ (.equal t u A) → Judg Γ (.equal u t A)
  | trans {Γ t u v A} : Judg Γ (.equal t u A) → Judg Γ (.equal u v A) →
      Judg Γ (.equal t v A)
  | convEq {Γ t u A B i} : Judg Γ (.equal t u A) → Judg Γ (.equal A B (.sort i)) →
      Judg Γ (.equal t u B)
  -- congruence
  | piCong {Γ k A A' B B' i j} : Judg Γ (.equal A A' (.sort i)) →
      Judg (A :: Γ) (.equal B B' (.sort j)) →
      Judg Γ (.equal (.pi k A B) (.pi k A' B') (.sort (max i j)))
  | lamCong {Γ k A A' b b' B i j} : Judg Γ (.equal A A' (.sort i)) →
      Judg (A :: Γ) (.typed B (.sort j)) → Judg (A :: Γ) (.equal b b' B) →
      Judg Γ (.equal (.lam k A b) (.lam k A' b') (.pi k A B))
  | appCong {Γ k f f' a a' A B} : Judg Γ (.equal f f' (.pi k A B)) →
      Judg Γ (.equal a a' A) → Judg Γ (.equal (.app k f a) (.app k f' a') (B.inst a))
  | letCong {Γ k A A' a a' b b' B i} : Judg Γ (.equal A A' (.sort i)) →
      Judg Γ (.equal a a' A) → Judg (A :: Γ) (.equal b b' B) →
      Judg Γ (.equal (.letE k A a b) (.letE k A' a' b') (B.inst a))
  | abortCong {Γ A A' e e' i} : Judg Γ (.equal A A' (.sort i)) →
      Judg Γ (.equal e e' .void) → Judg Γ (.equal (.abort A e) (.abort A' e') A)
  | idCong {Γ A A' x x' y y' i} : Judg Γ (.equal A A' (.sort i)) →
      Judg Γ (.equal x x' A) → Judg Γ (.equal y y' A) →
      Judg Γ (.equal (.id A x y) (.id A' x' y') (.sort i))
  | reflCong {Γ A A' x x' i} : Judg Γ (.equal A A' (.sort i)) → Judg Γ (.equal x x' A) →
      Judg Γ (.equal (.refl A x) (.refl A' x') (.id A x x))
  | jCong {Γ A A' x x' P P' d d' y y' q q' i j} : Judg Γ (.equal A A' (.sort i)) →
      Judg Γ (.equal x x' A) → Judg Γ (.equal y y' A) → Judg Γ (.equal q q' (.id A x y)) →
      Judg Γ (.equal P P' (.pi true A (.pi true (.id A.shift x.shift (.var 0)) (.sort j)))) →
      Judg Γ (.equal d d' (.app true (.app true P x) (.refl A x))) →
      Judg Γ (.equal (.jElim A x P d y q) (.jElim A' x' P' d' y' q')
        (.app true (.app true P y) q))
  | primCong {Γ o p a a' i} : Sg.primitives o = some p →
      Judg Γ (.fieldsEqual a a' (bound p.args) blank) →
      Judg p.args.reverse (.typed p.result (.sort i)) →
      Judg Γ (.equal (.prim o a) (.prim o a') (p.result.instSpine a))
  | dataCong {Γ f F j M p p' ix ix'} : Sg.families f = some F → F.members[j]? = some M →
      Judg Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judg Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)) →
      Judg Γ (.typed (.data f j p ix) (.sort F.level)) →
      Judg Γ (.equal (.data f j p ix) (.data f j p' ix') (.sort F.level))
  | conCong {Γ f F j M c C p p' a a'} : Sg.families f = some F → F.members[j]? = some M →
      M.ctors[c]? = some C →
      Judg Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judg Γ (.fieldsEqual a a' (entries f F.params.length 0 C.args) (p.spineSub blank)) →
      Judg Γ (.typed (.data f j p (resultIndices f F C p a)) (.sort F.level)) →
      Judg Γ (.equal (.con f j c p a) (.con f j c p' a')
        (.data f j p (resultIndices f F C p a)))
  | elimCong {Γ f F j M p p' ms ms' hs hs' ix ix' s s' l motive} : Sg.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judg Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judg Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judg Γ (.fieldsEqual hs hs' (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judg Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)) →
      Judg Γ (.equal s s' (.data f j p ix)) →
      Judg Γ (.equal (.elim f j p ms hs ix s) (.elim f j p' ms' hs' ix' s')
        (.app true (apps motive [] ix) s))
  -- computation
  | beta {Γ k A b B a i j} : Judg Γ (.typed A (.sort i)) →
      Judg (A :: Γ) (.typed B (.sort j)) → Judg (A :: Γ) (.typed b B) →
      Judg Γ (.typed a A) → Judg Γ (.equal (.app k (.lam k A b) a) (b.inst a) (B.inst a))
  | zeta {Γ k A a b B i} : Judg Γ (.typed A (.sort i)) → Judg Γ (.typed a A) →
      Judg (A :: Γ) (.typed b B) → Judg Γ (.equal (.letE k A a b) (b.inst a) (B.inst a))
  | jRefl {Γ A x P d y A' x'} : Judg Γ (.typed (.jElim A x P d y (.refl A' x'))
        (.app true (.app true P y) (.refl A' x'))) →
      Judg Γ (.typed d (.app true (.app true P y) (.refl A' x'))) →
      Judg Γ (.equal (.jElim A x P d y (.refl A' x')) d
        (.app true (.app true P y) (.refl A' x')))
  | litCaseBranch {Γ P bs d v body T} : bs.IsBranches → Judg Γ (.typed (.litCase P bs d (.lit v)) T) →
      bs.find v = some body → Judg Γ (.typed body T) →
      Judg Γ (.equal (.litCase P bs d (.lit v)) body T)
  | litCaseFallback {Γ P bs d v T} : bs.IsBranches → Judg Γ (.typed (.litCase P bs d (.lit v)) T) →
      bs.find v = none → Judg Γ (.typed d T) →
      Judg Γ (.equal (.litCase P bs d (.lit v)) d T)
  | primCompute {Γ o p a out i} : Sg.primitives o = some p → p.lookup a = some out →
      a.Scoped 0 → out.Scoped 0 → a.IsSpine →
      Judg Γ (.fields a (bound p.args) blank) →
      Judg p.args.reverse (.typed p.result (.sort i)) →
      Judg Γ (.typed out (p.result.instSpine a)) →
      Judg Γ (.equal (.prim o a) out (p.result.instSpine a))
  | unfold {Γ g A body i} : Sg.definitions g = some (A, body) → A.Scoped 0 → body.Scoped 0 →
      Judg [] (.typed A (.sort i)) →
      Judg [] (.typed body A) → Judg Γ (.equal (.const g) body A)
  | iota {Γ f F j M c C p ms hs ix p' a method T} : Sg.families f = some F →
      F.members[j]? = some M → M.ctors[c]? = some C →
      hs.get (F.methodIndex j c) = some method → p.IsSpine → a.IsSpine →
      Judg Γ (.typed (.elim f j p ms hs ix (.con f j c p' a)) T) →
      Judg Γ (.typed (elimReduct f F C p ms hs a method) T) →
      Judg Γ (.equal (.elim f j p ms hs ix (.con f j c p' a))
        (elimReduct f F C p ms hs a method) T)
  -- literal case
  | litCase {Γ P bs d s i} : bs.IsBranches → Judg Γ (.typed P (.pi true .litTy (.sort i))) →
      (∀ v body, bs.find v = some body → Judg Γ (.typed body (.app true P (.lit v)))) →
      (∀ v, bs.find v = none → Judg Γ (.typed d (.app true P (.lit v)))) →
      Judg Γ (.typed s .litTy) →
      Judg Γ (.typed (.litCase P bs d s) (.app true P s))
  | litCaseCong {Γ P P' bs bs' d d' s s' i} : bs.IsBranches → bs'.IsBranches → Judg Γ (.equal P P' (.pi true .litTy (.sort i))) →
      (∀ v, (bs.find v).isSome = (bs'.find v).isSome) →
      (∀ v body body', bs.find v = some body → bs'.find v = some body' →
        Judg Γ (.equal body body' (.app true P (.lit v)))) →
      (∀ v, bs.find v = none → Judg Γ (.equal d d' (.app true P (.lit v)))) →
      Judg Γ (.equal s s' .litTy) →
      Judg Γ (.equal (.litCase P bs d s) (.litCase P' bs' d' s') (.app true P s))
  -- a source case is typed as the recursor with the same arguments, and is equal to it
  | split {Γ f F j M p ms hs ix s l motive} : Sg.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judg Γ (.fields p (bound F.params) blank) →
      Judg Γ (.fields ms (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judg Γ (.fields hs (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judg Γ (.fields ix (bound M.indices) (p.spineSub blank)) →
      Judg Γ (.typed s (.data f j p ix)) →
      Judg Γ (.typed (.split f j p ms hs ix s) (.app true (apps motive [] ix) s))
  | splitCong {Γ f F j M p p' ms ms' hs hs' ix ix' s s' l motive} : Sg.families f = some F →
      F.members[j]? = some M → ms.get j = some motive →
      Judg Γ (.fieldsEqual p p' (bound F.params) blank) →
      Judg Γ (.fieldsEqual ms ms' (motiveTele f F l 0 F.members) (p.spineSub blank)) →
      Judg Γ (.fieldsEqual hs hs' (methodTele f F) (ms.spineSub (p.spineSub blank))) →
      Judg Γ (.fieldsEqual ix ix' (bound M.indices) (p.spineSub blank)) →
      Judg Γ (.equal s s' (.data f j p ix)) →
      Judg Γ (.equal (.split f j p ms hs ix s) (.split f j p' ms' hs' ix' s')
        (.app true (apps motive [] ix) s))
  | splitElim {Γ f j p ms hs ix s T} : Judg Γ (.typed (.split f j p ms hs ix s) T) →
      Judg Γ (.typed (.elim f j p ms hs ix s) T) →
      Judg Γ (.equal (.split f j p ms hs ix s) (.elim f j p ms hs ix s) T)
  -- a higher-order primitive abbreviates the application of its definition to all the arguments
  | call {Γ g ks a T} : Sg.operations g = some ks → a.Fits ks →
      Judg Γ (.typed (apps (.const g) ks a) T) → Judg Γ (.typed (.call g ks a) T)
  | callCong {Γ g ks a a' T} : Sg.operations g = some ks → a.Fits ks → a'.Fits ks →
      Judg Γ (.equal (apps (.const g) ks a) (apps (.const g) ks a') T) →
      Judg Γ (.equal (.call g ks a) (.call g ks a') T)
  | callApps {Γ g ks a T} : Sg.operations g = some ks → a.Fits ks →
      Judg Γ (.typed (apps (.const g) ks a) T) →
      Judg Γ (.equal (.call g ks a) (apps (.const g) ks a) T)

end LambdaP.Full
