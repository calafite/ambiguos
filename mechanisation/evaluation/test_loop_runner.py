# author: Walter Linhares
# created: 2026-12-26
# modified: 2026-12-26
"""test the loop measurement runner's depth policy."""

import unittest

import loop_runner


class DepthTests(unittest.TestCase):
    """check the depth sequence and inconclusive stop rule."""

    def test_refines_first_nonstuck_depth(self):
        """check every missing depth between the last stuck and first other result."""
        results = {1: "mismatch", 2: "mismatch", 3: "mismatch", 4: "mismatch", 6: "memory"}
        self.assertEqual(loop_runner.next_depth(results), 5)

    def test_stops_after_two_resource_failures(self):
        """stop after two consecutive results that are neither stuck nor proved."""
        results = {1: "mismatch", 2: "mismatch", 3: "mismatch", 4: "mismatch", 6: "memory", 5: "memory", 8: "memory"}
        self.assertIsNone(loop_runner.next_depth(results))


    def test_mismatch_is_not_claimed_as_loop_stuck(self):
        """retain the kernel diagnostic without inventing its stuck constant."""
        self.assertEqual(loop_runner.classify("(kernel) declaration type mismatch"), "mismatch")

    def test_timeout_is_not_a_proof(self):
        """keep a timeout separate from successful certification."""
        self.assertEqual(loop_runner.classify("exit=timeout seconds=600 peak_mb=1"), "timeout")

    def test_excessive_memory_is_memory(self):
        """recognize Lean's reported memory ceiling."""
        self.assertEqual(loop_runner.classify("(kernel) excessive memory consumption detected"), "memory")

    def test_initial_depth(self):
        """start at the requested first depth."""
        self.assertEqual(loop_runner.next_depth({}), 1)

    def test_stops_on_proof(self):
        """stop when the first successful scheduled depth is checked."""
        self.assertIsNone(loop_runner.next_depth({1: "proved"}))


if __name__ == "__main__":
    unittest.main()
