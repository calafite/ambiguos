# author: Walter Linhares
# created: 2026-12-26
# modified: 2026-12-26
"""check that measurement preserves exit status and enforces time limits."""

import pathlib
import subprocess
import sys
import unittest

SCRIPT = pathlib.Path(__file__).with_name("measure.py")


class MeasureTests(unittest.TestCase):
    """exercise the measurement program with real child processes."""

    def test_child_failure(self):
        """preserve a failing child's exit code and print the measurement."""
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "5", sys.executable, "-c", "raise SystemExit(7)"],
            capture_output=True, text=True, timeout=10, check=False,
        )
        self.assertEqual(result.returncode, 7, result.stdout + result.stderr)
        self.assertIn("exit=7", result.stdout)
        self.assertIn("peak_mb=", result.stdout)

    def test_descendant_timeout(self):
        """kill descendants holding output pipes when the deadline expires."""
        code = (
            "import subprocess, sys, time; "
            "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(10)']); "
            "time.sleep(10)"
        )
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "0.2", sys.executable, "-c", code],
            capture_output=True, text=True, timeout=5, check=False,
        )
        self.assertEqual(result.returncode, 124, result.stdout + result.stderr)
        self.assertIn("exit=timeout", result.stdout)

    def test_timeout(self):
        """report a timeout and return the standard timeout exit status."""
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "0.2", sys.executable, "-c", "import time; time.sleep(10)"],
            capture_output=True, text=True, timeout=5, check=False,
        )
        self.assertEqual(result.returncode, 124, result.stdout + result.stderr)
        self.assertIn("exit=timeout", result.stdout)


if __name__ == "__main__":
    unittest.main()
