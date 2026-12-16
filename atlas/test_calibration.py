"""Exhaustive and certificate-replay tests for the calibration classifier."""

import json
import subprocess
import sys
import unittest
from itertools import product
from pathlib import Path

from calibration import calibrate, replay_assignment, replay_combination


class CalibrationTest(unittest.TestCase):
    def test_inconsistent_certificate(self):
        result = calibrate([1, 1], [0, 1], 0, 1)
        self.assertEqual(result["status"], "inconsistent")
        self.assertEqual(result["rank"], 1)
        self.assertEqual(result["compatible_count"], 0)
        self.assertEqual(replay_combination([1, 1], [0, 1], result["witness_combination"], 1), (0, 1))

    def test_rank_uses_rows_after_an_early_obstruction(self):
        answer = calibrate([0, 1, 2], 1, 3, 3)
        self.assertEqual((answer["rank"], answer["nullity"]), (2, 1))
        self.assertEqual(answer["status"], "inconsistent")
        self.assertEqual(answer["witness_combination"], 1)

    def test_determined_certificate_and_assignment(self):
        result = calibrate([0b11, 0b10], [1, 0], 0b01, 2)
        self.assertEqual(result["status"], "determined")
        self.assertEqual(result["value"], 1)
        self.assertEqual(replay_combination([0b11, 0b10], [1, 0], result["combination"], 2), (1, 1))
        self.assertTrue(replay_assignment([0b11, 0b10], [1, 0], result["assignment"], 2))
        self.assertEqual(result["compatible_count"], 1)
        self.assertEqual(result["rank"], 2)

    def test_ambiguous_assignments_and_silent_xor(self):
        result = calibrate([0b11], [1], 0b01, 2)
        self.assertEqual(result["status"], "ambiguous")
        a, b = result["assignments"]
        self.assertEqual(a ^ b, result["silent_xor"])
        self.assertEqual(result["values"], [a & 1, b & 1])
        self.assertTrue(replay_assignment([0b11], [1], a, 2))
        self.assertTrue(replay_assignment([0b11], [1], b, 2))
        self.assertEqual(result["compatible_count"], 2)
        self.assertEqual(result["rank"], 1)

    def test_empty_and_malformed(self):
        result = calibrate([], [], 0, 3)
        self.assertEqual(result["status"], "determined")
        self.assertEqual(result["compatible_count"], 8)
        self.assertEqual(result["value"], 0)
        for args in [([1], [], 0, 1), ([2], [0], 0, 1), ([1], [0], 2, 1),
                     ([1], [0, 1], 0, 1), ([1], [1.0], 0, 1),
                     ([1], ["1"], 0, 1), ([1], True, 0, 1),
                     ([1], [0], False, 1), ([True], [0], 0, 1)]:
            with self.assertRaises(ValueError):
                calibrate(*args)

    def test_exhaustive_small_systems(self):
        # Every two-variable system is checked against direct enumeration.
        for n in range(4):
            for rows in product(range(4), repeat=n):
                for rhs in product((0, 1), repeat=n):
                    solutions = [x for x in range(4)
                                 if all(((row & x).bit_count() & 1) == bit
                                        for row, bit in zip(rows, rhs))]
                    for target in range(4):
                        values = {((x & target).bit_count() & 1) for x in solutions}
                        result = calibrate(list(rows), list(rhs), target, 2)
                        span = {0}
                        for row in rows:
                            span |= {m ^ row for m in span}
                        self.assertEqual(1 << result["rank"], len(span))
                        self.assertEqual(result["rank"] + result["nullity"], 2)
                        if not solutions:
                            self.assertEqual(result["status"], "inconsistent")
                            mask = result["witness_combination"]
                            self.assertEqual(replay_combination(rows, rhs, mask, 2), (0, 1))
                        elif len(values) == 1:
                            self.assertEqual(result["status"], "determined")
                            self.assertEqual(result["value"], values.pop())
                            self.assertIn(result["assignment"], solutions)
                            self.assertEqual(replay_combination(rows, rhs, result["combination"], 2),
                                             (target, result["value"]))
                        else:
                            self.assertEqual(result["status"], "ambiguous")
                            self.assertEqual(set(result["values"]), {0, 1})
                            left, right = result["assignments"]
                            self.assertIn(left, solutions)
                            self.assertIn(right, solutions)
                            self.assertEqual(left ^ right, result["silent_xor"])
                            self.assertEqual((result["silent_xor"] & target).bit_count() % 2, 1)
                        self.assertEqual(result["compatible_count"], len(solutions))

    def test_cli(self):
        root = Path(__file__).resolve().parents[1]
        request = {"width": 2, "rows": [3], "rhs": [1], "target": 1}
        completed = subprocess.run([sys.executable, str(root / "atlas/calibration.py")],
                                   input=json.dumps(request), text=True,
                                   capture_output=True, check=True)
        self.assertEqual(json.loads(completed.stdout)["status"], "ambiguous")


if __name__ == "__main__":
    unittest.main()
