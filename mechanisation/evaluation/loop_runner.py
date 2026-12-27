# author: Walter Linhares
# created: 2026-12-26
# modified: 2026-12-26
"""run and record bounded translation attempts for selected native facts."""

import argparse
import csv
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

DEPTHS = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128, 256)
FIELDS = ("package", "module", "native_fact", "theorem", "depth", "outcome", "seconds", "peak_mib", "raw")


def next_depth(results):
    """choose a scheduled depth and refine the first mismatch transition."""
    recent = list(results.values())[-2:]
    if len(recent) == 2 and all(item not in ("mismatch", "proved") for item in recent):
        return None
    first = next((depth for depth in DEPTHS if depth in results and results[depth] != "mismatch"), None)
    if first is not None:
        lower = max((depth for depth in DEPTHS if depth < first and results.get(depth) == "mismatch"), default=0)
        for depth in range(lower + 1, first):
            if depth not in results:
                return depth
        if results[first] == "proved":
            return None
    return next((depth for depth in DEPTHS if depth not in results), None)


def classify(output):
    """classify only diagnostics emitted by the attempted kernel check."""
    if "PROVED:" in output:
        return "proved"
    if "declaration type mismatch" in output:
        return "mismatch"
    if "out of memory" in output.lower() or "excessive memory consumption" in output.lower():
        return "memory"
    if "deep recursion" in output.lower():
        return "recursion"
    if "exit=timeout" in output:
        return "timeout"
    return "error"


def lean_source(row, depth):
    """build one isolated Lean command while preserving the full diagnostic."""
    return f'''import LambdaP.Certify
import {row["module"]}
open Lean Elab Command LambdaP.Certify
set_option Elab.async false
set_option maxRecDepth 100000
/-- run one translation and report the checked result. -/
elab "#measure " target:ident : command => liftCoreM do
  let name ← realizeGlobalConstNoOverload target
  try
    let state ← attempt [name] false {depth}
    report state name
    IO.println s!"PROVED: {{state.facts}}, unrolled {{state.unrolled.toList}}"
  catch failure =>
    IO.println s!"REFUSED: {{← failure.toMessageData.toString}}"
#measure {row["candidate_theorem"]}
'''


def wait_memory():
    """wait until the machine reports at least 1200 MiB available."""
    while True:
        values = Path("/proc/meminfo").read_text().splitlines()
        available = next(int(line.split()[1]) for line in values if line.startswith("MemAvailable:"))
        if available >= 1200 * 1024:
            return
        time.sleep(10)


def prepare_child():
    """give the measurement process a low priority and an unlimited stack."""
    os.nice(19)
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))


def record(path, row):
    """append one durable result, creating the column header when needed."""
    exists = path.exists() and path.stat().st_size > 0
    with path.open("a", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
        if not exists:
            writer.writeheader()
        row.setdefault("raw", "-")
        writer.writerow(row)
        file.flush()
        os.fsync(file.fileno())


def measure(row, depth, args, index):
    """run a single process and save raw output before recording its result."""
    wait_memory()
    source = args.scratch / f"loop-{index}-{depth}.lean"
    source.write_text(lean_source(row, depth))
    raw = args.raw / f"loop-{index}-{depth}.txt"
    suffix = 1
    while raw.exists():
        raw = args.raw / f"loop-{index}-{depth}-{suffix}.txt"
        suffix += 1
    command = [sys.executable, str(args.measure), "600", str(args.lean), "-M", "3500", "--tstack=1000000", str(source)]
    environment = os.environ.copy()
    environment["LEAN_PATH"] = args.lean_path
    environment["LEAN_NUM_THREADS"] = "1"
    with raw.open("w") as output:
        subprocess.run(command, cwd=args.cwd, env=environment, stdout=output, stderr=subprocess.STDOUT, preexec_fn=prepare_child, check=False)
    text = raw.read_text()
    timing = re.search(r"exit=([^ ]+) seconds=([0-9.]+) peak_mb=([0-9.]+)", text)
    result = {"package": row["package"], "module": row["module"], "native_fact": row["native_fact"],
              "theorem": row["candidate_theorem"], "depth": depth, "outcome": classify(text),
              "seconds": timing.group(2) if timing else "", "peak_mib": timing.group(3) if timing else "", "raw": str(raw)}
    record(args.output, result)
    return result["outcome"]


def previous(path, fact):
    """recover the latest measured outcome at each depth from the raw output."""
    if not path.exists():
        return {}
    results = {}
    with path.open(newline="") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            if row["native_fact"] == fact and row["depth"] and row["raw"]:
                results[int(row["depth"])] = classify(Path(row["raw"]).read_text())
    return results


def run(args):
    """run one package in list order, skipping modules with no compiled artifact."""
    args.raw.mkdir(parents=True, exist_ok=True)
    args.scratch.mkdir(parents=True, exist_ok=True)
    with args.list.open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    for index, row in enumerate(rows):
        if row["package"] != args.package:
            continue
        artifact = Path(*row["module"].split(".")).with_suffix(".olean")
        if not any((Path(base) / artifact).exists() for base in args.lean_path.split(":")):
            record(args.output, {"package": row["package"], "module": row["module"],
                   "native_fact": row["native_fact"], "theorem": row["candidate_theorem"], "outcome": "module not built"})
            continue
        results = previous(args.output, row["native_fact"])
        while (depth := next_depth(results)) is not None:
            results[depth] = measure(row, depth, args, index)
            if results[depth] == "error":
                break


def main():
    """parse explicit paths so results cannot silently use another toolchain."""
    parser = argparse.ArgumentParser()
    for name in ("list", "output", "raw", "scratch", "cwd", "lean", "measure"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--package", required=True)
    parser.add_argument("--lean-path", required=True)
    run(parser.parse_args())


if __name__ == "__main__":
    main()
