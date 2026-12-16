"""Check exact witnesses, contradiction certificates and sparse observations."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from .pair_audit import audit
    from .test_scatter_pairs import REST, TILT, QUARTER, repeat
else:
    from pair_audit import audit
    from test_scatter_pairs import REST, TILT, QUARTER, repeat


class PairAuditTests(unittest.TestCase):
    def witness(self, observations, error=0):
        result = audit(observations, error)
        self.assertEqual(result["status"], "possible")
        loads = list(map(F, result["outgoing"]))
        self.assertEqual(len(loads), len(observations)+1)
        for i, x in enumerate(loads):
            self.assertTrue(0 <= x <= F(1, 2*4**i))
        recovered = [-loads[0]-loads[1], *(x-y for x, y in zip(loads, loads[2:]))]
        for x, y in zip(observations, recovered, strict=True):
            if x is not None:
                self.assertLessEqual(abs(F(x)-y), F(error))

    def test_forward_model(self):
        for phases in product((REST, TILT, QUARTER), repeat=5):
            self.witness(list(map(str, repeat(phases))))

    def test_all_short_partial_scans(self):
        # Independent oracle. Rescale by 128, so all bounds and supplied
        # readings are integral. Every feasible interval has integral ends.
        possible = set()
        for a, b, c, d in product(range(65), range(17), range(5), range(2)):
            possible.add((-a-b, a-c, b-d))
        projected = {}
        for mask in product((True, False), repeat=3):
            projected[mask] = {tuple(x if keep else None for x, keep in zip(p, mask))
                               for p in possible}
        for data in product((None, -81, -4, -1, 0, 1, 4, 16, 65), repeat=3):
            values = [None if x is None else str(F(x, 128)) for x in data]
            mask = tuple(x is not None for x in data)
            if data in projected[mask]:
                self.witness(values)
            else:
                report = audit(values)
                self.assertEqual(report["status"], "impossible")
                self.assertGreater(F(report["gap"]), 0)
                core = [x if i in report["pairs"] else None for i, x in enumerate(values)]
                threshold = F(report["core_error_threshold"])
                self.witness(core, str(threshold))
                self.assertEqual(audit(core, str(threshold*F(99,100)))["status"], "impossible")
                core_mask = tuple(x is not None for x in core)
                self.assertNotIn(tuple(x if keep else None for x, keep in zip(data, core_mask)),
                                 projected[core_mask])
                for i in report["pairs"]:
                    self.witness(core[:i] + [None] + core[i+1:])

    def test_arbitrarily_long_chains(self):
        for k in (0, 1, 4, 12, 40):
            data = [0] + [0, None]*k + [str(F(1, 2*4**(2*k)))]
            report = audit(data)
            self.assertEqual(report["status"], "impossible")
            self.assertEqual(sorted(report["pairs"]), [0, *range(1, len(data), 2)])
            for i in report["pairs"]:
                self.witness(data[:i] + [None] + data[i+1:])

    def test_chain_tolerance(self):
        for k in (0, 1, 4, 12, 40):
            size = F(1, 2*4**(2*k))
            threshold = size/(k+2)
            data = [0] + [0, None]*k + [str(size)]
            self.witness(data, str(threshold))
            below = threshold - threshold / 10**50
            result = audit(data, str(below))
            self.assertEqual(result["status"], "impossible")
            self.assertEqual(F(result["gap"]), size - (k+2)*below)
            self.assertEqual(F(result["core_error_threshold"]), threshold)
        with self.assertRaises(ValueError):
            audit([0], "-1/10")

    def test_noisy_scan_oracle(self):
        # Exhaust all scaled outgoing loads for three cells. Integer
        # differences and error bounds give integral interval endpoints.
        signals = [(-a-b, a-c) for a, b, c in product(range(17), range(5), range(2))]
        for x, y, e in product(range(-23, 5, 2), range(-3, 21, 2), range(1, 4)):
            values = [str(F(x, 32)), str(F(y, 32))]
            tol = str(F(e, 32))
            if any(abs(i-x) <= e and abs(j-y) <= e for i, j in signals):
                self.witness(values, tol)
            else:
                result = audit(values, tol)
                self.assertEqual(result["status"], "impossible")
                for i in result["pairs"]:
                    self.witness([v if j in result["pairs"] and i != j else None
                                  for j, v in enumerate(values)], tol)

    def test_cli(self):
        for data, code in (([0], 0), ([0, "1/2"], 1), ([False], 2), ([], 2),
                           ([0.25], 2), (["1/0"], 2), ({}, 2)):
            run = subprocess.run([sys.executable, "-B", Path(__file__).with_name("pair_audit.py")],
                                 text=True, input=json.dumps(data), capture_output=True)
            self.assertEqual(run.returncode, code, run.stderr)
            if code != 2:
                self.assertIn("status", json.loads(run.stdout))


if __name__ == "__main__":
    unittest.main()
