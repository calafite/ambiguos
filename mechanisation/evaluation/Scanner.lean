/-
author: Walter Linhares
created: 2026-12-26
modified: 2026-12-26
-/

import LambdaP.Certify

open Lean Elab Command

namespace CertifyEvaluation

/-- records the visited declarations and the relevant reachable constants. -/
structure Reach where
  visited : NameSet := {}
  facts : NameSet := {}
  partials : NameSet := {}

/-- visits declaration types and values once, including partial recursive bodies.
missing declarations cause an error instead of an incomplete result. -/
partial def visit (env : Environment) (name : Name) (state : Reach) : Except String Reach := do
  if state.visited.contains name then return state
  let some info := env.find? name | throw s!"missing declaration: {name}"
  let mut next := { state with visited := state.visited.insert name }
  if let .axiomInfo _ := info then
    if LambdaP.Certify.isNativeFact name then
      next := { next with facts := next.facts.insert name }
  let mut parts := [info.type]
  if let some value := info.value? true then parts := value :: parts
  if let .inductInfo family := info then
    for member in family.all do
      next ← visit env member next
    for constructor in family.ctors do
      next ← visit env constructor next
  if let .ctorInfo constructor := info then
    next ← visit env constructor.induct next
  if let .opaqueInfo _ := info then
    if let some body := LambdaP.Certify.recursiveBody? env name then
      next := { next with partials := next.partials.insert name }
      parts := body.type :: body.value :: parts
      for member in body.all do
        next ← visit env member.getPrefix next
  for part in parts do
    for used in part.getUsedConstants do
      next ← visit env used next
  return next

/-- lists dependencies visited by the certificate traversal.
partial blocks and inductive families include all members and constructors. -/
def dependencies (env : Environment) (name : Name) (info : ConstantInfo) : Array Name := Id.run do
  let mut names := info.type.getUsedConstants
  if let some value := info.value? true then names := names ++ value.getUsedConstants
  if let .inductInfo family := info then
    names := names ++ family.all.toArray ++ family.ctors.toArray
  if let .ctorInfo constructor := info then names := names.push constructor.induct
  if let .opaqueInfo _ := info then
    if let some body := LambdaP.Certify.recursiveBody? env name then
      names := names ++ body.type.getUsedConstants ++ body.value.getUsedConstants
      names := names ++ body.all.toArray.map Name.getPrefix
  return names

/-- computes all names which reach native axioms from the selected roots.
each reachable declaration and edge is visited once; missing declarations fail. -/
partial def nativeSet (env : Environment) (roots : Array Name) : Except String NameSet := do
  let mut pending := roots.toList
  let mut queued : NameSet := {}
  for root in roots do queued := queued.insert root
  let mut reverse : NameMap (Array Name) := {}
  let mut facts : List Name := []
  while let name :: rest := pending do
    pending := rest
    let some info := env.find? name | throw s!"missing declaration: {name}"
    if let .axiomInfo _ := info then
      if LambdaP.Certify.isNativeFact name then facts := name :: facts
    for used in dependencies env name info do
      let parents := (reverse.find? used).getD #[]
      reverse := reverse.insert used (parents.push name)
      unless queued.contains used do
        queued := queued.insert used
        pending := used :: pending
  let mut reached : NameSet := {}
  let mut candidates := facts
  while let name :: rest := candidates do
    candidates := rest
    unless reached.contains name do
      reached := reached.insert name
      for parent in (reverse.find? name).getD #[] do
        unless reached.contains parent do candidates := parent :: candidates
  return reached

/-- checks whether a declaration belongs to an imported module under the prefix.
unknown module ownership is excluded rather than attributed to the package. -/
def owned (env : Environment) (modulePrefix : String) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some index =>
    let moduleName := env.header.moduleNames[index]!.toString
    moduleName == modulePrefix || moduleName.startsWith (modulePrefix ++ ".")

/-- scans imported theorems under a module prefix and prints one row per native theorem.
failures in dependency traversal are reported and stop the scan. -/
elab "#scan_certify " modulePrefix:str : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name info =>
    match info with
    | .thmInfo _ => if owned env modulePrefix.getString name then names.push name else names
    | _ => names
  let names := names.qsort Name.quickLt
  let reached ← match nativeSet env names with
    | .ok reached => pure reached
    | .error message => throwError "{message}"
  let mut count : Nat := 0
  let mut partialCount : Nat := 0
  for name in names do
    if reached.contains name then
      let result ← match visit env name {} with
        | .ok result => pure result
        | .error message => throwError "{message}"
      count := count + 1
      unless result.partials.isEmpty do partialCount := partialCount + 1
      logInfo m!"theorem {name}; facts {result.facts.toList}; partials {result.partials.toList}"
  logInfo m!"summary native-theorems {count}; partial-theorems {partialCount}"

end CertifyEvaluation
