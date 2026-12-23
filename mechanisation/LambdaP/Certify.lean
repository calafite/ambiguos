/-
author: Walter Linhares
created: 2026-12-22
modified: 2026-12-22
-/

import Lean

/-!
# certificates for run facts

`#certify thm` takes a theorem which rests on `native_decide` facts about
`partial` definitions and builds a theorem with the same statement which rests
on none of them.

every partial constant which the proof reaches is replaced by a finite
unrolling of its body, every constant which mentions a replaced constant is
copied, and every native axiom becomes a theorem proved by `Eq.refl true`.
the kernel checks each declaration, so nothing here has to be trusted: if the
translation or the chosen depth is wrong, the kernel rejects it.
-/

open Lean Elab Command

namespace LambdaP.Certify

/-- the depth and names of one attempt. -/
structure State where
  depth : Nat
  renamed : NameMap Name := {}
  facts : Nat := 0
  unrolled : NameSet := {}

abbrev CertifyM := StateT State CoreM

/-- is this constant an axiom made by `native_decide`. -/
def isNativeFact (name : Name) : Bool :=
  name.components.any (· == `_native)

/-- the unsafe recursive definition behind a partial constant, if there is
one. it is the body which the compiler runs. -/
def recursiveBody? (env : Environment) (name : Name) : Option DefinitionVal :=
  match env.find? (name ++ `_unsafe_rec) with
  | some (.defnInfo body) => some body
  | _ => none

/-- the name of the copy of a constant at one depth. -/
def copyName (depth : Nat) (name : Name) : Name :=
  (`Certified).str s!"d{depth}" ++ name

/-- rewrites every constant through a table of new names. -/
def rename (table : NameMap Name) (expr : Expr) : Expr :=
  expr.replace fun
    | .const name levels => (table.find? name).map (mkConst · levels)
    | _ => none

/-- hands one declaration to the kernel. -/
def declare (declaration : Declaration) : CertifyM Unit :=
  (withOptions (fun options => Elab.async.set options false) (addDecl declaration) : CoreM Unit)

/-- records that `old` is to be replaced by `new`. -/
def bind (old new : Name) : CertifyM Unit :=
  modify fun state => { state with renamed := state.renamed.insert old new }

/-- a copy of a definition under a new name, with constants renamed. -/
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
      | none =>
          translateUsed [constant.type, constant.value]
          let table := (← get).renamed
          if rename table constant.type != constant.type ||
              rename table constant.value != constant.value then
            throwError "{name} is opaque, mentions a partial constant and has no body"
          bind name name
  | .axiomInfo constant =>
      translateUsed [constant.type]
      if isNativeFact name then
        proveFact name constant
      else
        bind name name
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
  | .recInfo recursor =>
      translateUsed [recursor.type]
      bind name name
  | .quotInfo _ => bind name name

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
  let fresh := copyName (← get).depth name
  if isTheorem then
    declare <| .thmDecl { name := fresh, levelParams := levels, type := newType, value := newValue }
  else
    defineCopy fresh levels newType newValue
  bind name fresh

/-- turns a native axiom into a theorem which the kernel checks by
computation. -/
partial def proveFact (name : Name) (fact : AxiomVal) : CertifyM Unit := do
  let type := rename (← get).renamed fact.type
  let some (_, _, expected) := type.eq?
    | throwError "native fact {name} is not an equation"
  let fresh := copyName (← get).depth name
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
  let level (member : Name) (index : Nat) : Name := (copyName depth member).str s!"level{index}"
  for (member, constant, _) in constants do
    let table := (← get).renamed
    defineCopy (level member 0) constant.levelParams (rename table constant.type)
      (rename table constant.value)
  for index in [1:depth + 1] do
    let below := members.foldl (init := (← get).renamed) fun table member =>
      table.insert (member ++ `_unsafe_rec) (level member (index - 1))
    for (member, constant, body) in constants do
      defineCopy (level member index) constant.levelParams (rename below constant.type)
        (rename below body.value)
  for member in members do
    bind member (level member depth)
    modify fun state => { state with unrolled := state.unrolled.insert member }

end

/-- one attempt at one depth. the environment is restored if it fails. -/
def attempt (target : Name) (depth : Nat) : CoreM State := do
  let saved ← getEnv
  try
    let (_, state) ← (translate target).run { depth }
    return state
  catch failure =>
    setEnv saved
    throw failure

/-- tries doubling depths up to a bound. -/
partial def search (target : Name) (depth limit : Nat) : CoreM State := do
  try
    attempt target depth
  catch failure =>
    if depth * 2 > limit then throw failure
    search target (depth * 2) limit

/-- `#certify thm` checks that `thm` holds without its native facts, trying
unrolling depths up to the optional bound. -/
syntax (name := certifyCommand) "#certify " ident (num)? : command

elab_rules : command
  | `(#certify $target:ident $[$bound:num]?) => liftCoreM do
      let name ← realizeGlobalConstNoOverload target
      let limit := bound.map (·.getNat) |>.getD 64
      let state ← search name 1 limit
      let some certified := state.renamed.find? name | throwError "nothing was translated"
      if certified == name then throwError "{name} rests on no native fact"
      let before := (← getConstInfo name).type
      let after := (← getConstInfo certified).type
      let statement := if before == after then m!"the same statement"
        else m!"the translated statement {after}"
      let axioms ← collectAxioms certified
      let allowed ← collectAxioms name
      if let some extra := axioms.find? fun used =>
          isNativeFact used || used == ``sorryAx || !allowed.contains used && used != ``Classical.choice then
        throwError "the certificate of {name} rests on {extra}"
      logInfo m!"{name} certified at depth {state.depth} for {statement}; \
        unrolled {state.unrolled.toList}; native facts proved: {state.facts}; axioms: {axioms.toList}"

end LambdaP.Certify
