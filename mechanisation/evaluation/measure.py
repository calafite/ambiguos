# author: Walter Linhares
# created: 2026-12-26
# modified: 2026-12-26
"""run a command under a deadline and report its peak child memory on linux."""

import math
import os
import resource
import signal
import subprocess
import sys
import time


def terminate(process):
    """stop the child's process group and reap the child; propagate other errors."""
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait(timeout=10)


def measure(limit, command):
    """run one command and print status, wall time, and peak child rss in mib.

    the child has its own process group; a timeout kills that group. invalid
    commands and failure to reap are errors rather than measured results.
    """
    start = time.monotonic()
    process = subprocess.Popen(command, start_new_session=True)
    try:
        status = process.wait(timeout=limit)
        label = str(status)
        result = status if status >= 0 else 128 - status
    except subprocess.TimeoutExpired:
        terminate(process)
        label = "timeout"
        result = 124
    elapsed = time.monotonic() - start
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    print(f"exit={label} seconds={elapsed:.3f} peak_mb={peak:.3f}", flush=True)
    return result


def main(arguments):
    """validate the positive deadline and command; return a process status."""
    if len(arguments) < 2:
        raise ValueError("expected a positive deadline and a command")
    limit = float(arguments[0])
    if not math.isfinite(limit) or limit <= 0:
        raise ValueError("deadline must be positive and finite")
    return measure(limit, arguments[1:])


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"measurement error: {error}", file=sys.stderr)
        sys.exit(2)
