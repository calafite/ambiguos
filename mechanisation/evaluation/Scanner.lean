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
  let mut count : Nat := 0
  let mut partialCount : Nat := 0
  for name in names do
    let result ← match visit env name {} with
      | .ok result => pure result
      | .error message => throwError "{message}"
    unless result.facts.isEmpty do
      count := count + 1
      unless result.partials.isEmpty do partialCount := partialCount + 1
      logInfo m!"theorem {name}; facts {result.facts.toList}; partials {result.partials.toList}"
  logInfo m!"summary native-theorems {count}; partial-theorems {partialCount}"

end CertifyEvaluation
