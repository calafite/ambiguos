/-
author: Walter Linhares
created: 2026-12-27
modified: 2026-12-27
-/

import LambdaP.Certify

open Lean Elab Command LambdaP.Certify

/-- tries one theorem at each depth given and prints the outcome of each attempt. a changed statement is permitted. -/
elab "#depths " target:ident depths:num* : command => liftCoreM do
  let name ← realizeGlobalConstNoOverload target
  for depth in depths do
    let start ← IO.monoMsNow
    let outcome ← try
        let state ← attempt [name] false depth.getNat
        pure s!"proved, unrolled {state.unrolled.toList}"
      catch failure => do
        let text ← failure.toMessageData.toString
        pure s!"refused: {(text.replace "\n" " ").take 330}"
    IO.println s!"{name} at depth {depth.getNat}: {outcome} ({(← IO.monoMsNow) - start} ms)"
