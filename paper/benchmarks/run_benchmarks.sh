#!/usr/bin/env bash
# author: Walter Linhares
# created: 2026-12-16
# modified: 2026-12-25
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT_DIR"

BIN="$(cabal list-bin ambiguos)"
RTS_FLAGS=("+RTS" "-M1g" "-RTS")

TMPBIN="$(mktemp /tmp/lazynat_native.XXXXXX)"
cleanup() {
    rm -f "$TMPBIN"
}
trap cleanup EXIT

echo "=== Ambiguos Paper Benchmarks & Exploit Probes ==="
echo "Binary: $BIN"
echo "Host: $(uname -srm)"
echo

echo "--- 1. Soundness Exploit Probes (all must be REJECTED) ---"
EXPLOITS=(
    "paper/benchmarks/exploit_hole1_partial_void.amb"
    "paper/benchmarks/exploit_hole2_positivity.amb"
    "paper/benchmarks/exploit_hole3_fake_ctor.amb"
    "paper/benchmarks/exploit_hole4_occurs.amb"
    "paper/benchmarks/exploit_hole6_type_in_type.amb"
    "paper/benchmarks/exploit_open_byrun.amb"
    "paper/benchmarks/exploit_unstratified_byrun.amb"
)

for probe in "${EXPLOITS[@]}"; do
    set +e
    output="$(timeout 60 "$BIN" "${RTS_FLAGS[@]}" check "$probe" 2>&1)"
    status=$?
    set -e
    if [ "$status" -eq 0 ]; then
        echo "FAIL: $probe was unexpectedly accepted!"
        exit 1
    fi
    echo "[REJECTED exit=$status] $probe"
    printf '%s\n' "$output" | sed 's/^/  | /'
done
echo

echo "--- 2. Core Kernel Verification & Trust Footprint ---"
for core_bench in \
    "paper/benchmarks/lazynat_core.amb" \
    "paper/benchmarks/bench_collatz_byrun.amb"
do
    echo "[check --core --trust] $core_bench"
    timeout 60 "$BIN" "${RTS_FLAGS[@]}" check --core --trust "$core_bench" | sed 's/^/  | /'
done
echo

echo "--- 3. Primality Check Timing Comparison (n = 25013, 3 runs each) ---"
python3 - "$BIN" <<'PY'
import statistics
import subprocess
import sys
import time

bin_path = sys.argv[1]
rts = ["+RTS", "-M1g", "-RTS"]

def run_timed(label, args):
    times_ms = []
    last_out = ""
    for i in range(3):
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["timeout", "60", bin_path, *rts, *args],
            capture_output=True,
            text=True,
        )
        dt = (time.perf_counter() - t0) * 1000.0
        if proc.returncode != 0:
            print(f"FAIL: {label} exited with {proc.returncode}")
            print(proc.stdout)
            print(proc.stderr)
            sys.exit(1)
        times_ms.append(dt)
        last_out = proc.stdout.strip()
    mean_ms = statistics.mean(times_ms)
    med_ms = statistics.median(times_ms)
    print(f"{label}: runs={[round(x, 2) for x in times_ms]} ms | median={med_ms:.2f} ms | mean={mean_ms:.2f} ms")
    for line in last_out.splitlines():
        print(f"  | {line}")
    return med_ms, mean_ms

k_med, k_mean = run_timed("bench_prime_kernel (Refl)", ["check", "--core-steps", "1000000", "paper/benchmarks/bench_prime_kernel.amb"])
b_med, b_mean = run_timed("bench_prime_byrun  (byRun)", ["check", "--trust", "paper/benchmarks/bench_prime_byrun.amb"])
print(f"Speedup (median): {k_med / b_med:.2f}x | Speedup (mean): {k_mean / b_mean:.2f}x")
PY
echo

echo "--- 4. Native Compilation & Reuse/Sharing Differential Check ---"
timeout 60 "$BIN" "${RTS_FLAGS[@]}" compile "paper/benchmarks/lazynat_native.amb" -o "$TMPBIN" | sed 's/^/  | /'
OUT_DEFAULT="$(env -u AMB_RTS_FORCE_SHARE "$TMPBIN")"
OUT_FORCED="$(AMB_RTS_FORCE_SHARE=1 "$TMPBIN")"
echo "Native stdout (AMB_RTS_FORCE_SHARE unset): $OUT_DEFAULT"
echo "Native stdout (AMB_RTS_FORCE_SHARE=1)    : $OUT_FORCED"
if [ "$OUT_DEFAULT" != "ok" ] || [ "$OUT_FORCED" != "ok" ]; then
    echo "FAIL: native output mismatch or unexpected output"
    exit 1
fi
echo
echo "All probes, core checks, benchmarks, and native checks passed."
