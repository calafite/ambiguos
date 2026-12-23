/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-23
-/

import Lean

/-!
# certificates for run facts

`#certify thm₁ thm₂ …` takes theorems which rest on `native_decide` facts
about `partial` definitions and builds proofs of the same statements which rest
on none of them.

every partial constant which the proofs reach is replaced by a finite
unrolling of its body, every constant which mentions a replaced constant is
copied, and every native axiom becomes a theorem proved by `Eq.refl`. the
kernel checks each declaration, so the translation and the chosen depth need
not be trusted. all the targets of one command share one depth and one table
of replacements, so their facts are interpreted together.

`#certify` insists that the statements are unchanged. `#certify_translation`
also accepts targets whose statements mention a partial constant, and then
proves only the translated statements.

a certificate proves its statement and nothing else: it says nothing about
greater depths, about the compiled program, or about other theorems.

the only axioms any generated declaration may rest on are `propext`, `Classical.choice`
and `Quot.sound`. the command trusts the running kernel and the declarations
already in the environment; an independent checker is needed for more.
-/

open Lean Elab Command

namespace LambdaP.Certify

/-- the depth and names of one attempt. -/
structure State where
  depth : Nat
  scope : Name
  renamed : NameMap Name := {}
  facts : Nat := 0
  unrolled : NameSet := {}
  declared : Array Name := #[]

abbrev CertifyM := StateT State CoreM

/-- the axioms of Lean's logic which a certificate may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- is this constant named like an axiom made by `native_decide`. the name
only selects what to try to prove; the kernel decides whether it holds. -/
def isNativeFact (name : Name) : Bool :=
  name.components.any (· == `_native)

/-- the recursive definition behind a partial constant, if there is one. it
must have the safety level which lean gives to the body of a partial
definition. -/
def recursiveBody? (env : Environment) (name : Name) : Option DefinitionVal :=
  match env.find? (name ++ `_unsafe_rec) with
  | some (.defnInfo body) => if body.safety == .partial then some body else none
  | _ => none

/-- the name of the copy of a constant in the current attempt. -/
def copyName (name : Name) : CertifyM Name := do
  let state ← get
  return (state.scope.str s!"d{state.depth}") ++ name

/-- rewrites every constant through a table of new names. -/
def rename (table : NameMap Name) (expr : Expr) : Expr :=
  expr.replace fun
    | .const name levels => (table.find? name).map (mkConst · levels)
    | _ => none

/-- hands one declaration to the kernel. checking is forced on, whatever the
surrounding options say. -/
def declare (declaration : Declaration) : CertifyM Unit := do
  (withOptions (fun options =>
    debug.skipKernelTC.set (Elab.async.set options false) false) (addDecl declaration) : CoreM Unit)
  modify fun state =>
    { state with declared := state.declared ++ declaration.getNames.toArray }

/-- records that `old` is to be replaced by `new`. -/
def bind (old new : Name) : CertifyM Unit :=
  modify fun state => { state with renamed := state.renamed.insert old new }

/-- a copy of a definition under a new name. -/
def defineCopy (name : Name) (levels : List Name) (type value : Expr) : CertifyM Unit :=
  declare <| .defnDecl {
    name, levelParams := levels, type, value
    hints := .regular 0, safety := .safe }

mutual

/-- translates every constant used by some expressions. -/
partial def translateUsed (exprs : List Expr) : CertifyM Unit := do
  for expr in exprs do
    for used in expr.getUsedConstants do
      translate used

/-- makes sure that the table says what stands for `name` at this depth. a
constant which reaches no partial constant and no native fact stays itself. -/
partial def translate (name : Name) : CertifyM Unit := do
  if (← get).renamed.contains name then return
  let env ← getEnv
  let some info := env.find? name | throwError "unknown constant {name}"
  match info with
  | .opaqueInfo constant =>
      match recursiveBody? env name with
      | some body => unrollBlock body
      | none => keepUnchanged name [constant.type, constant.value]
  | .axiomInfo constant =>
      if isNativeFact name then
        translateUsed [constant.type]
        proveFact name constant
      else
        keepUnchanged name [constant.type]
  | .defnInfo constant =>
      bind name name
      copyIfChanged name constant.levelParams constant.type constant.value false
  | .thmInfo constant =>
      bind name name
      copyIfChanged name constant.levelParams constant.type constant.value true
  | .inductInfo family => keepFamily family.all
  | .ctorInfo constructor =>
      translate constructor.induct
      bind name name
  | .recInfo recursor => keepUnchanged name [recursor.type]
  | .quotInfo _ => bind name name

/-- keeps a constant which the generator cannot copy, and refuses it if its
declaration mentions a replaced constant. -/
partial def keepUnchanged (name : Name) (parts : List Expr) : CertifyM Unit := do
  bind name name
  translateUsed parts
  let table := (← get).renamed
  if parts.any fun part => rename table part != part then
    throwError "{name} mentions a partial constant or a native fact, and the generator \
      cannot copy it"

/-- an inductive family stays as it is. the generator does not copy families,
so one whose declaration mentions a replaced constant is refused. -/
partial def keepFamily (members : List Name) : CertifyM Unit := do
  for member in members do bind member member
  for member in members do
    let some (.inductInfo family) := (← getEnv).find? member | throwError "{member} is no family"
    for part in member :: family.ctors do
      let type := (← getConstInfo part).type
      translateUsed [type]
      if rename (← get).renamed type != type then
        throwError "the inductive type {member} mentions a partial constant, which the \
          generator does not translate"
    for constructor in family.ctors do bind constructor constructor

/-- copies a definition or theorem whose type or proof mentions a replaced
constant. -/
partial def copyIfChanged (name : Name) (levels : List Name) (type value : Expr)
    (isTheorem : Bool) : CertifyM Unit := do
  translateUsed [type, value]
  let table := (← get).renamed
  let newType := rename table type
  let newValue := rename table value
  if newType == type && newValue == value then return
  let fresh ← copyName name
  if isTheorem then
    declare <| .thmDecl { name := fresh, levelParams := levels, type := newType, value := newValue }
  else
    defineCopy fresh levels newType newValue
  bind name fresh

/-- turns a native axiom into a theorem which the kernel checks by
computation. -/
partial def proveFact (name : Name) (fact : AxiomVal) : CertifyM Unit := do
  let type := rename (← get).renamed fact.type
  let some (carrier, _, expected) := type.eq?
    | throwError "native fact {name} is not an equation"
  unless carrier.isConstOf ``Bool && expected.isConstOf ``true do
    throwError "{name} does not have the form of a native fact"
  let fresh ← copyName name
  let proof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) expected
  try
    declare <| .thmDecl { name := fresh, levelParams := fact.levelParams, type, value := proof }
  catch failure =>
    throwError "the kernel does not compute {name} to {expected} at depth {(← get).depth}\n\
      {failure.toMessageData}"
  bind name fresh
  modify fun state => { state with facts := state.facts + 1 }

/-- defines the approximants of a block of partial constants. level zero is
the inhabitation witness and each further level runs the body once over the
level below. -/
partial def unrollBlock (first : DefinitionVal) : CertifyM Unit := do
  let env ← getEnv
  let members := first.all.map Name.getPrefix
  let mut constants := []
  for member in members do
    let some (.opaqueInfo constant) := env.find? member
      | throwError "{member} has a recursive body but is not opaque"
    let some body := recursiveBody? env member
      | throwError "{member} has no recursive body"
    constants := constants ++ [(member, constant, body)]
  for member in members do bind member member
  for (_, constant, body) in constants do
    let outside := (constant.type.getUsedConstants ++ constant.value.getUsedConstants ++
      body.value.getUsedConstants).filter fun used => !first.all.contains used
    for used in outside do translate used
  let depth := (← get).depth
  let mut bases := []
  for (member, constant, body) in constants do
    bases := bases ++ [(member, constant, body, ← copyName member)]
  let level (base : Name) (index : Nat) : Name := base.str s!"level{index}"
  for (_, constant, _, base) in bases do
    let table := (← get).renamed
    defineCopy (level base 0) constant.levelParams (rename table constant.type)
      (rename table constant.value)
  for index in [1:depth + 1] do
    let below := bases.foldl (init := (← get).renamed) fun table (member, _, _, base) =>
      table.insert (member ++ `_unsafe_rec) (level base (index - 1))
    for (_, constant, body, base) in bases do
      defineCopy (level base index) constant.levelParams (rename below constant.type)
        (rename below body.value)
  for (member, _, _, base) in bases do
    bind member (level base depth)
    modify fun state => { state with unrolled := state.unrolled.insert member }

end

/-- the axioms and the missing constants reached from the given constants.
every constant is visited once, so auditing a long unrolling stays linear in
its length. -/
partial def usedAxioms (env : Environment) (roots : List Name) : List Name :=
  visit roots {} []
where
  visit : List Name → NameSet → List Name → List Name
    | [], _, found => found
    | name :: rest, seen, found =>
      if seen.contains name then visit rest seen found else
      match env.find? name with
      | none => visit rest (seen.insert name) (name :: found)
      | some (.axiomInfo _) =>
          visit (info name ++ rest) (seen.insert name) (name :: found)
      | some _ => visit (info name ++ rest) (seen.insert name) found
  info (name : Name) : List Name :=
    (env.find? name).map (·.getUsedConstantsAsSet.toList) |>.getD []

/-- a namespace under which nothing has been declared by an earlier command. -/
partial def freshScope (env : Environment) (target : Name) (depth : Nat) (index : Nat := 0) :
    Name :=
  let scope := (`Certified ++ target).str s!"run{index}"
  let taken := env.constants.fold (init := false) fun found name _ =>
    found || scope.isPrefixOf (privateToUserName name)
  if taken then freshScope env target depth (index + 1) else scope

/-- translates all targets at one depth and audits the results. the
environment is restored if anything fails. -/
def attempt (targets : List Name) (unchanged : Bool) (depth : Nat) : CoreM State := do
  let saved ← getEnv
  try
    let start : State := { depth, scope := freshScope saved targets.head! depth }
    let (_, state) ← (targets.forM translate).run start
    if state.facts == 0 then throwError "the targets rest on no native fact"
    for target in targets do
      let some certified := state.renamed.find? target | throwError "{target} was not translated"
      let before := (← getConstInfo target).type
      let after := (← getConstInfo certified).type
      if unchanged && before != after then
        throwError "the translation changes the statement of {target}; \
          #certify_translation proves the translated statement"
    let results := targets.filterMap state.renamed.find?
    let reached := usedAxioms (← getEnv) (state.declared.toList ++ results)
    if let some extra := reached.find? fun used => !standardAxioms.contains used then
      throwError "the certificate rests on {extra}"
    return state
  catch failure =>
    setEnv saved
    throw failure

/-- tries doubling depths up to a bound. -/
partial def search (targets : List Name) (unchanged : Bool) (depth limit : Nat) :
    CoreM State := do
  try
    attempt targets unchanged depth
  catch failure =>
    if depth * 2 > limit then throw failure
    search targets unchanged (depth * 2) limit

/-- reports what each target now rests on. -/
def report (state : State) (target : Name) : CoreM Unit := do
  let some certified := state.renamed.find? target | return
  let before := (← getConstInfo target).type
  let after := (← getConstInfo certified).type
  let statement := if before == after then m!"the same statement"
    else m!"the translated statement, not the original: {after}"
  logInfo m!"{target} certified at depth {state.depth} for {statement}; \
    unrolled {state.unrolled.toList}; native facts proved: {state.facts}; \
    axioms: {(← collectAxioms certified).toList}"

/-- the common part of the two commands. -/
def certify (targets : Array Ident) (bound : Option (TSyntax `num)) (unchanged : Bool) :
    CoreM Unit := do
  let names ← (targets.map (·.raw)).toList.mapM fun target => realizeGlobalConstNoOverload target
  for name in names do
    let .thmInfo _ := ← getConstInfo name | throwError "{name} is not a theorem"
  let limit := bound.map (·.getNat) |>.getD 64
  if limit == 0 then throwError "the depth bound must be positive"
  let state ← search names unchanged 1 limit
  names.forM (report state)

/-- proves the statements of the targets without their native facts, trying
unrolling depths up to the optional bound. -/
syntax (name := certifyCommand) "#certify " ident+ (num)? : command

/-- the same, for targets whose statements mention partial constants. -/
syntax (name := certifyTranslationCommand) "#certify_translation " ident+ (num)? : command

elab_rules : command
  | `(#certify $targets:ident* $[$bound:num]?) =>
      liftCoreM (certify targets bound true)
  | `(#certify_translation $targets:ident* $[$bound:num]?) =>
      liftCoreM (certify targets bound false)

end LambdaP.Certify
