/-
author: Walter Linhares
created: 2026-12-26
modified: 2026-12-26
-/

import evaluation.Scanner
import CertifyTests.Examples

open Lean Elab Command CertifyEvaluation

/-- checks the fixture's totals and representative reachable declarations.
any changed count or missing witness causes elaboration to fail. -/
elab "#check_scanner" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name info =>
    match info with
    | .thmInfo _ => if owned env "CertifyTests.Examples" name then names.push name else names
    | _ => names
  let reached ← match nativeSet env names with
    | .ok reached => pure reached
    | .error message => throwError "{message}"
  if let .ok _ := nativeSet env #[`CertifyEvaluation.missingFixture] then
    throwError "missing declarations must fail the scan"
  let mut nativeCount : Nat := 0
  let mut partialCount : Nat := 0
  for name in names do
    let result ← match visit env name {} with
      | .ok result => pure result
      | .error message => throwError "{message}"
    unless reached.contains name == !result.facts.isEmpty do
      throwError "reachability mismatch for {name}"
    unless result.facts.isEmpty do
      nativeCount := nativeCount + 1
      unless result.partials.isEmpty do partialCount := partialCount + 1
  unless nativeCount == 15 && partialCount == 12 do
    throwError "unexpected fixture counts: {nativeCount}, {partialCount}"
  let .ok deep := visit env ``LambdaP.CertifyExamples.exists_deep {}
    | throwError "could not inspect the partial fixture"
  unless deep.partials.contains ``LambdaP.CertifyExamples.nonstandard && !deep.facts.isEmpty do
    throwError "partial fixture lost its expected dependencies"
  let .ok plain := visit env ``LambdaP.CertifyExamples.lie {}
    | throwError "could not inspect the non-partial fixture"
  unless plain.partials.isEmpty && !plain.facts.isEmpty do
    throwError "non-partial fixture has unexpected dependencies"

#check_scanner
#scan_certify "CertifyTests.Examples"
