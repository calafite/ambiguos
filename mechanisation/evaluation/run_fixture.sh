#!/usr/bin/env bash
# author: Walter Linhares
# created: 2026-12-26
# modified: 2026-12-26

set -euo pipefail

# check the shared machine before starting a build; fail if memory is low.
check_memory() {
    local available
    available=$(free -m | awk '/^Mem:/ {print $7}')
    if [[ ! $available =~ ^[0-9]+$ || $available -lt 1200 ]]; then
        printf 'insufficient available memory: %s MB\n' "$available" >&2
        return 1
    fi
}

# build and check the fixture, preserving raw logs without overwriting them.
# the output directory must not already exist; any failed command stops the run.
run_fixture() {
    local output=$1
    local workspace=$2
    mkdir "$output"
    mkdir -p "$workspace/evaluation"
    check_memory
    env LEAN_NUM_THREADS=2 nice -n 19 ionice -c 3 timeout 240 \
        lake --wfail build CertifyTests.Examples 2>&1 | tee "$output/build.txt"
    check_memory
    env LEAN_NUM_THREADS=2 nice -n 19 ionice -c 3 timeout 120 \
        lake --wfail env lean -E warning -o "$workspace/evaluation/Scanner.olean" \
        evaluation/Scanner.lean 2>&1 | tee "$output/scanner-build.txt"
    check_memory
    env LEAN_NUM_THREADS=2 nice -n 19 ionice -c 3 timeout 120 \
        lake --wfail env sh -c 'LEAN_PATH="$LEAN_PATH:$1" exec lean -E warning evaluation/ScannerExamples.lean' \
        sh "$workspace" 2>&1 | tee "$output/scanner-test.txt"
}

if [[ $# -ne 2 || ! -d "$2" ]]; then
    printf 'usage: %s NEW_OUTPUT_DIRECTORY EXISTING_WORKSPACE_DIRECTORY\n' "$0" >&2
    exit 2
fi
run_fixture "$1" "$2"
