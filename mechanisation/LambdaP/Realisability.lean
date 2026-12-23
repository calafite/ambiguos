/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-22
-/
import LambdaP.Simulation
import LambdaP.Sharing

/-!
# realisability over Lean's own logic

a semantic type pairs a Lean type with the set of runtime values realising
each of its elements. each typing rule, paired with its erasure, is a lemma
preserving realisation. Lean's `Prop` is impredicative and proof irrelevant,
and `Eq`, `Acc` and `Quot` are Lean's own, so the lemmas cover those features
without a separate model.

this is semantic typing, rule by rule. it does not formalise a syntax of
typing derivations, and general inductive families are represented only by
booleans, naturals and W-types.
-/

namespace LambdaP

universe u v w

/-- a type of the model together with its realisation relation. -/
structure SemType where
  carrier : Sort u
  real : Val → carrier → Prop

/-- every successful run of the expression returns a realiser of the element.
a run need not exist. -/
def Realises (run : Runtime) (env : Val) (expr : Expr) (A : SemType.{u}) (a : A.carrier) : Prop :=
  ∀ steps unfoldings value, Eval run env expr steps unfoldings value → A.real value a

/-- a numeral as a value. -/
def natV : Nat → Val
  | 0 => .con 0 .nil
  | n + 1 => .con 1 (.pair (natV n) .nil)

namespace SemType

/-- natural numbers are realised by their constructor trees. -/
def nat : SemType where
  carrier := Nat
  real value n := value = natV n

/-- booleans are realised by their two constructors. -/
def bool : SemType where
  carrier := Bool
  real value b := value = .con (cond b 1 0) .nil

/-- a proposition: its proofs are erased, so every value realises them. -/
def proof (P : Prop) : SemType where
  carrier := P
  real _ _ := True

/-- a universe: types are erased. -/
def universeOf : SemType where
  carrier := SemType.{u}
  real _ _ := True

/-- a product whose argument is kept at runtime. -/
def pi (run : Runtime) (A : SemType.{u}) (B : A.carrier → SemType.{v}) : SemType where
  carrier := (a : A.carrier) → (B a).carrier
  real value f :=
    ∃ env body, value = .clos env body ∧
      ∀ a argument, A.real argument a → Realises run (.pair argument env) body (B a) (f a)

/-- a product whose argument is erased: types, proofs and unused indices. -/
def pi0 {Domain : Sort w} (B : Domain → SemType.{v}) : SemType where
  carrier := (a : Domain) → (B a).carrier
  real value f := ∀ a, (B a).real value (f a)

/-- a quotient is realised by the realisers of any representative. -/
def quot (A : SemType.{u}) (r : A.carrier → A.carrier → Prop) : SemType where
  carrier := Quot r
  real value q := ∃ a, Quot.mk r a = q ∧ A.real value a

end SemType

open SemType

variable {run : Runtime} {env : Val}

/-- a variable realises what its value realises. -/
theorem realises_var {A : SemType} {a : A.carrier} {index value}
    (found : env.look index = some value) (good : A.real value a) :
    Realises run env (.var index) A a := by
  intro _ _ _ ran
  cases ran with
  | var looked => rw [found] at looked; cases looked; exact good

/-- kept abstraction. -/
theorem realises_lam {A : SemType} {B : A.carrier → SemType} {f : (a : A.carrier) → (B a).carrier}
    {body} (each : ∀ a argument, A.real argument a →
      Realises run (.pair argument env) body (B a) (f a)) :
    Realises run env (.lam body) (pi run A B) f := by
  intro _ _ _ ran
  cases ran
  exact ⟨env, body, rfl, each⟩

/-- kept application. -/
theorem realises_app {A : SemType} {B : A.carrier → SemType} {f : (a : A.carrier) → (B a).carrier}
    {a : A.carrier} {function argument}
    (first : Realises run env function (pi run A B) f)
    (second : Realises run env argument A a) :
    Realises run env (.app function argument) (B a) (f a) := by
  intro _ _ _ ran
  cases ran with
  | app ranFunction ranArgument ranBody =>
      obtain ⟨closed, body, same, each⟩ := first _ _ _ ranFunction
      cases same
      exact each a _ (second _ _ _ ranArgument) _ _ _ ranBody

/-- erased abstraction: the code is that of the body. -/
theorem realises_lam0 {Domain : Sort w} {B : Domain → SemType}
    {f : (a : Domain) → (B a).carrier} {body}
    (each : ∀ a, Realises run env body (B a) (f a)) :
    Realises run env body (pi0 B) f :=
  fun _ _ _ ran a => each a _ _ _ ran

/-- erased application: the code is that of the function. -/
theorem realises_app0 {Domain : Sort w} {B : Domain → SemType}
    {f : (a : Domain) → (B a).carrier} {function}
    (first : Realises run env function (pi0 B) f) (a : Domain) :
    Realises run env function (B a) (f a) :=
  fun _ _ _ ran => first _ _ _ ran a

/-- local definition. -/
theorem realises_let {A B : SemType} {a : A.carrier} {b : B.carrier} {bound body}
    (first : Realises run env bound A a)
    (second : ∀ value, A.real value a → Realises run (.pair value env) body B b) :
    Realises run env (.letE bound body) B b := by
  intro _ _ _ ran
  cases ran with
  | letE ranBound ranBody => exact second _ (first _ _ _ ranBound) _ _ _ ranBody

/-- a total global realises what its body realises. -/
theorem realises_global {A : SemType} {a : A.carrier} {name body}
    (defined : run.globals name = some body) (good : Realises run .nil body A a) :
    Realises run env (.glob name) A a := by
  intro _ _ _ ran
  cases ran with
  | glob found ranBody =>
      rw [defined] at found; cases found
      exact good _ _ _ ranBody

/-- the two boolean constructors. -/
theorem realises_bool (b : Bool) : Realises run env (.con (cond b 1 0) .nil) bool b := by
  intro _ _ _ ran
  cases ran with
  | con fields => cases fields; rfl

/-- boolean case analysis, with a dependent motive. -/
theorem realises_if {C : Bool → SemType} {b : Bool} {x : (C false).carrier} {y : (C true).carrier}
    {scrutinee no yes}
    (test : Realises run env scrutinee bool b)
    (onFalse : Realises run env no (C false) x) (onTrue : Realises run env yes (C true) y) :
    Realises run env (.case scrutinee (.alt 0 no (.alt 1 yes .noalt))) (C b)
      (Bool.rec (motive := fun b => (C b).carrier) x y b) := by
  intro _ _ _ ran
  cases ran with
  | caseCon ranScrutinee chosen ranBranch =>
      have shape := test _ _ _ ranScrutinee
      cases b <;> cases shape <;> simp [Expr.select] at chosen <;> subst chosen
      · exact onFalse _ _ _ ranBranch
      · exact onTrue _ _ _ ranBranch
  | caseLit ranScrutinee _ _ =>
      cases b <;> exact nomatch test _ _ _ ranScrutinee

/-- **boolean adequacy** in the model: a realised boolean which runs to true
denotes true. -/
theorem adequacy {e : Expr} {b : Bool} {steps unfoldings}
    (typed : Realises run env e bool b)
    (ran : Eval run env e steps unfoldings (.con 1 .nil)) : b = true := by
  have shape := typed _ _ _ ran
  cases b
  · cases shape
  · rfl

/-- proofs need no code of their own. -/
theorem realises_proof {P : Prop} (h : P) (e : Expr) : Realises run env e (proof P) h :=
  fun _ _ _ _ => trivial

/-- types need no code of their own. -/
theorem realises_type (A : SemType.{u}) (e : Expr) : Realises run env e universeOf.{u} A :=
  fun _ _ _ _ => trivial

/-- **subsingleton elimination of equality** into data. the proof is not run;
the compiled code is the base case. -/
theorem realises_transport {Point : Sort w} {a b : Point} {C : (y : Point) → a = y → SemType}
    {x : (C a rfl).carrier} {base} (good : Realises run env base (C a rfl) x) (h : a = b) :
    Realises run env (.jay base) (C b h) (Eq.rec (motive := fun y p => (C y p).carrier) x h) := by
  intro _ _ _ ran
  cases h
  cases ran with
  | jay ranBase => exact good _ _ _ ranBase

/-- elimination of falsehood compiles to a trap, which never returns. -/
theorem realises_abort {A : SemType} (h : False) : Realises run env .trap A h.elim :=
  h.elim

/-- the quotient constructor is erased. -/
theorem realises_quot_mk {A : SemType} {r : A.carrier → A.carrier → Prop} {a : A.carrier} {e}
    (good : Realises run env e A a) : Realises run env e (quot A r) (Quot.mk r a) :=
  fun _ _ _ ran => ⟨a, rfl, good _ _ _ ran⟩

/-- **quotient lifting** compiles to plain application. -/
theorem realises_quot_lift {A B : SemType} {r : A.carrier → A.carrier → Prop}
    {f : A.carrier → B.carrier} (respects : ∀ a b, r a b → f a = f b) {x : Quot r}
    {function argument}
    (first : Realises run env function (pi run A fun _ => B) f)
    (second : Realises run env argument (quot A r) x) :
    Realises run env (.app function argument) B (Quot.lift f respects x) := by
  intro _ _ _ ran
  cases ran with
  | app ranFunction ranArgument ranBody =>
      obtain ⟨closed, body, same, each⟩ := first _ _ _ ranFunction
      cases same
      obtain ⟨a, rfl, good⟩ := second _ _ _ ranArgument
      exact each a _ good _ _ _ ranBody

/-- the zero constructor. -/
theorem realises_zero : Realises run env (.con 0 .nil) nat (0 : Nat) := by
  intro _ _ _ ran
  cases ran with
  | con fields => cases fields; rfl

/-- the successor constructor. -/
theorem realises_succ {e : Expr} {n : Nat} (good : Realises run env e nat n) :
    Realises run env (.con 1 (.pair e .nil)) nat (n + 1 : Nat) := by
  intro _ _ _ ran
  cases ran with
  | con fields =>
      cases fields with
      | pair head tail =>
          cases tail
          have shape := good _ _ _ head
          exact congrArg (fun value => Val.con 1 (.pair value .nil)) shape

/-- case analysis on a natural number, with a dependent motive. -/
theorem realises_natCase {C : Nat → SemType} {n : Nat} {x : (C 0).carrier}
    {y : (m : Nat) → (C (m + 1)).carrier} {scrutinee zero succ}
    (test : Realises run env scrutinee nat n)
    (onZero : Realises run env zero (C 0) x)
    (onSucc : ∀ m value, value = natV m → Realises run (.pair value env) succ (C (m + 1)) (y m)) :
    Realises run env (.case scrutinee (.alt 0 zero (.alt 1 succ .noalt))) (C n)
      (Nat.rec (motive := fun n => (C n).carrier) x (fun m _ => y m) n) := by
  intro _ _ _ ran
  cases ran with
  | caseCon ranScrutinee chosen ranBranch =>
      have shape := test _ _ _ ranScrutinee
      cases n with
      | zero =>
          cases shape
          simp [Expr.select] at chosen
          subst chosen
          exact onZero _ _ _ ranBranch
      | succ m =>
          cases shape
          simp [Expr.select] at chosen
          subst chosen
          exact onSucc m _ rfl _ _ _ ranBranch
  | caseLit ranScrutinee _ _ =>
      cases n <;> exact nomatch test _ _ _ ranScrutinee

/-- the denotation of recursion along an accessibility proof. -/
def accFix {Point : Sort u} {r : Point → Point → Prop} {C : Point → Sort v}
    (step : (x : Point) → ((y : Point) → r y x → C y) → C x) (x : Point) (acc : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => step x ih) acc

/-- **well-founded recursion with an erased accessibility proof.** the compiled
global recurses on the data alone; the induction which shows it correct runs
on the proof, which exists only in the model. -/
theorem realises_wellFounded {A : SemType} {r : A.carrier → A.carrier → Prop}
    {C : A.carrier → SemType} {name body}
    (step : (x : A.carrier) → ((y : A.carrier) → r y x → (C y).carrier) → (C x).carrier)
    (defined : run.globals name = some (.lam body))
    (bodyGood : ∀ x (rec : (y : A.carrier) → r y x → (C y).carrier),
      (∀ y (smaller : r y x) env' argument, Realises run env' argument A y →
        Realises run env' (.app (.glob name) argument) (C y) (rec y smaller)) →
      ∀ value, A.real value x → Realises run (.pair value .nil) body (C x) (step x rec))
    (env' : Val) :
    Realises run env' (.glob name)
      (pi run A fun x => pi0 fun _ : Acc r x => C x) (accFix step) := by
  have closure : ∀ x (acc : Acc r x) value, A.real value x →
      Realises run (.pair value .nil) body (C x) (accFix step x acc) := by
    intro x acc
    induction acc with
    | intro x below ih =>
        intro value good
        apply bodyGood x (fun y smaller => accFix step y (below y smaller)) _ value good
        intro y smaller env'' argument argumentGood _ _ _ ran
        cases ran with
        | app ranFunction ranArgument ranBody =>
            cases ranFunction with
            | glob found ranLam =>
                rw [defined] at found; cases found
                cases ranLam
                exact ih y smaller _ (argumentGood _ _ _ ranArgument) _ _ _ ranBody
  apply realises_global defined
  intro _ _ _ ran
  cases ran
  exact ⟨.nil, body, rfl, fun x value good _ _ _ ranBody acc => closure x acc value good _ _ _ ranBody⟩

/-- trees with possibly functional branching, as in the thunked number. -/
inductive Tree (Shape : Type) (Position : Shape → Type) : Type where
  | sup (shape : Shape) (children : Position shape → Tree Shape Position)

/-- a node is realised by its tag and a closure which realises every subtree
when given a realiser of the position. -/
def Tree.real {Shape : Type} {Position : Shape → Type} (run : Runtime) (tag : Shape → Nat)
    (position : (shape : Shape) → Val → Position shape → Prop) :
    Val → Tree Shape Position → Prop
  | value, .sup shape children =>
    ∃ env body, value = .con (tag shape) (.pair (.clos env body) .nil) ∧
      ∀ p argument, position shape argument p →
        ∀ steps unfoldings result, Eval run (.pair argument env) body steps unfoldings result →
          Tree.real run tag position result (children p)

/-- the semantic type of such trees. -/
def SemType.tree {Shape : Type} {Position : Shape → Type} (run : Runtime) (tag : Shape → Nat)
    (position : (shape : Shape) → Val → Position shape → Prop) : SemType where
  carrier := Tree Shape Position
  real := Tree.real run tag position

/-- tree construction with a thunked child. -/
theorem realises_sup {Shape : Type} {Position : Shape → Type} {tag : Shape → Nat}
    {position : (shape : Shape) → Val → Position shape → Prop} {shape}
    {children : Position shape → Tree Shape Position} {body}
    (each : ∀ p argument, position shape argument p →
      Realises run (.pair argument env) body (tree run tag position) (children p)) :
    Realises run env (.con (tag shape) (.pair (.lam body) .nil)) (tree run tag position)
      (.sup shape children) := by
  intro _ _ _ ran
  cases ran with
  | con fields =>
      cases fields with
      | pair head tail =>
          cases head
          cases tail
          exact ⟨env, body, rfl, each⟩

/-- structural recursion on trees, functional children included, compiles to a
recursive global. -/
theorem realises_treeRec {Shape : Type} {Position : Shape → Type} {tag : Shape → Nat}
    {position : (shape : Shape) → Val → Position shape → Prop}
    {C : Tree Shape Position → SemType} {name body}
    (step : (shape : Shape) → (children : Position shape → Tree Shape Position) →
      ((p : Position shape) → (C (children p)).carrier) → (C (.sup shape children)).carrier)
    (defined : run.globals name = some (.lam body))
    (bodyGood : ∀ shape children (rec : (p : Position shape) → (C (children p)).carrier),
      (∀ p env' argument, Realises run env' argument (tree run tag position) (children p) →
        Realises run env' (.app (.glob name) argument) (C (children p)) (rec p)) →
      ∀ value, Tree.real run tag position value (.sup shape children) →
        Realises run (.pair value .nil) body (C (.sup shape children)) (step shape children rec))
    (env' : Val) :
    Realises run env' (.glob name) (pi run (tree run tag position) C)
      (Tree.rec (motive := fun t => (C t).carrier) step) := by
  have closure : ∀ t value, Tree.real run tag position value t →
      Realises run (.pair value .nil) body (C t)
        (Tree.rec (motive := fun t => (C t).carrier) step t) := by
    intro t
    induction t with
    | sup shape children ih =>
        intro value good
        apply bodyGood shape children
          (fun p => Tree.rec (motive := fun t => (C t).carrier) step (children p)) _ value good
        intro p env'' argument argumentGood _ _ _ ran
        cases ran with
        | app ranFunction ranArgument ranBody =>
            cases ranFunction with
            | glob found ranLam =>
                rw [defined] at found; cases found
                cases ranLam
                exact ih p _ (argumentGood _ _ _ ranArgument) _ _ _ ranBody
  apply realises_global defined
  intro _ _ _ ran
  cases ran
  exact ⟨.nil, body, rfl, fun t value good => closure t value good⟩

/-- partial constants: the unrolled auxiliary globals realise the iterates of
the denotation of the body, starting from the witness. -/
theorem realises_unrolling {A : SemType} {witness : A.carrier} {functional : A.carrier → A.carrier}
    (approximant : Nat → Expr) (top : Nat)
    (start : Realises run .nil (approximant 0) A witness)
    (next : ∀ j, j < top → ∀ x, Realises run .nil (approximant j) A x →
      Realises run .nil (approximant (j + 1)) A (functional x)) :
    ∀ j, j ≤ top →
      Realises run .nil (approximant j) A (Nat.rec witness (fun _ x => functional x) j) := by
  intro j
  induction j with
  | zero => intro _; exact start
  | succ j ih => intro bound; exact next j (by omega) _ (ih (by omega))

/-- **soundness of one run fact.** if the run of a closed boolean returns true
with `u` partial unfoldings, then in every unrolling of depth at least `u`
its denotation is true. -/
theorem run_fact_sound {program : Program} (formed : program.WellFormed) {k e s u} {b : Bool}
    (ran : Eval program.source .nil e s u (.con 1 .nil)) (deep : u ≤ k)
    (typed : Realises (program.target k false) .nil (e.unroll fun _ => k) bool b) : b = true :=
  adequacy typed (simulation_ground formed ran deep (.con .nil))

/-- **run facts of a sharing runtime.** the recorded run may have shared its
globals. some depth then makes every unrolling at least that deep satisfy the
fact, although the count the shared run performed is not such a depth. -/
theorem run_fact_shared {program : Program} (formed : program.WellFormed) {e cache n}
    {b : Bool}
    (ran : Shared program.source (fun _ => none) .nil e cache n (.con 1 .nil)) :
    ∃ depth, ∀ k, depth ≤ k →
      Realises (program.target k false) .nil (e.unroll fun _ => k) bool b → b = true := by
  obtain ⟨⟨steps, unfoldings, replay⟩, _⟩ := ran.unshare (Cache.sound_empty _)
  exact ⟨unfoldings, fun k deep typed => run_fact_sound formed replay deep typed⟩

end LambdaP
