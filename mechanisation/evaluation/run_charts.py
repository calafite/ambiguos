# author: Walter Linhares
# created: 2026-12-27
# modified: 2026-12-27
"""measures the chart facts of smale6: the command alone, and unrolling followed by the converter of the study."""
import argparse, csv, os, pathlib, re, resource, subprocess, tempfile, time

HEADER = """import NativeTrust
import Depths
import {module}
open Lean Elab Command LambdaP.Certify
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""

ALONE = HEADER + "#depths {theorem} {depth}\n"

JOINED = HEADER + """
/-- declares the unrolled copy of a definition at one depth. -/
elab "#unroll " target:ident depth:num : command => liftCoreM do
  let name ← realizeGlobalConstNoOverload target
  let start : LambdaP.Certify.State := {{ depth := depth.getNat, scope := `Unrolled }}
  let _ ← (translate name).run start
#unroll Lean6.Special.Comp.C4.chartOK {depth}
theorem Joined.chart : Unrolled.d{depth}.{statement} := by kdecide
#print axioms Joined.chart
"""


def prepare():
    """gives the measured process a low priority and a large stack."""
    os.nice(19)
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY,) * 2)


def outcome(text):
    """reads the outcome from what lean printed. a failure is looked for before a success."""
    if "excessive memory" in text:
        return "out of memory"
    if "deep recursion" in text:
        return "deep recursion"
    if "declaration type mismatch" in text:
        return "stuck"
    if "sorryAx" in text or "error" in text:
        return "error"
    if ": proved" in text or "'Joined.chart' depends on axioms" in text:
        return "proved"
    return "error"


def measure(lean, source, limit):
    """runs lean once and returns the outcome and the seconds which it took."""
    with tempfile.TemporaryDirectory() as folder:
        program = pathlib.Path(folder) / "Chart.lean"
        program.write_text(source)
        start = time.time()
        try:
            done = subprocess.run([lean, "-M", "3500", "--tstack=1000000", str(program)], capture_output=True, text=True, timeout=limit, preexec_fn=prepare)
            result = outcome(done.stdout + done.stderr)
        except subprocess.TimeoutExpired:
            result = "time limit"
        return result, f"{time.time() - start:.1f}"


def main():
    """measures the chart facts of the list, whose modules must be built and on LEAN_PATH."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="the lean binary of the toolchain of the package")
    parser.add_argument("sources", type=pathlib.Path, help="the folder lean/sections6-9 of smale6")
    parser.add_argument("--first", type=int, help="measure only this many facts")
    parser.add_argument("--limit", type=int, default=600, help="seconds for each run")
    options = parser.parse_args()
    facts = csv.DictReader((pathlib.Path(__file__).parent / "facts.tsv").open(), delimiter="\t")
    charts = [fact for fact in facts if ".K4.C4.Run." in fact["module"]][: options.first]
    for fact in charts:
        module = fact["module"]
        text = (options.sources / (module.replace(".", "/") + ".lean")).read_text()
        statement = "Lean6.Special.Comp.C4." + re.search(r"theorem ok : (.*) := by", text)[1].replace("mu", "Lean6.Special.Comp.C4.mu")
        least = 16 if "P32003" in module else 31
        for way, source, depth in (("alone", ALONE, least), ("alone", ALONE, 256), ("joined", JOINED, least)):
            program = source.format(module=module, theorem=fact["theorem"], depth=depth, statement=statement)
            print(fact["theorem"], way, depth, *measure(options.lean, program, options.limit), sep="\t", flush=True)


if __name__ == "__main__":
    main()
