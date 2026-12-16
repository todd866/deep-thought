"""Independent exact tests for phase_pairs."""
import itertools
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import phase_pairs
else:
    import phase_pairs


def brute(values):
    n = len(values)
    vals = list(map(Fraction, values))
    M = max(abs(vals[(i + 1) % n] - vals[i]) for i in range(n))
    aps = [(abs(vals[i + n // 2] - vals[i]), (i, i + n // 2))
            for i in range(n // 2)]
    allp = [(abs(vals[j] - vals[i]), (i, j))
            for i in range(n) for j in range(i + 1, n)]
    d, pair = min(aps, key=lambda x: (x[0], x[1]))
    ad, apair = min(allp, key=lambda x: (x[0], x[1]))
    return M, d, pair, ad, apair


class PhasePairsTests(unittest.TestCase):
    def test_square_and_exact_midpoint(self):
        report = phase_pairs.audit({"values": [1, 1, -1, -1]})
        self.assertEqual(report["M"], 2)
        self.assertEqual(report["d"], 2)
        self.assertEqual(report["midpoint"], 0)
        self.assertEqual(report["d_over_2"], 1)
        self.assertEqual(report["worst_pair"], [0, 2])
        self.assertTrue(report["d_le_M"])

    def test_alias_and_distinct_all_pair_minimum(self):
        report = phase_pairs.audit({"values": ["0", "1/2", "0", "1/2"]})
        self.assertEqual(report["d"], 0)
        self.assertEqual(report["all_pair_min"], 0)
        self.assertEqual(report["worst_pair"], [0, 2])
        self.assertEqual(report["closest_pair"], [0, 2])

    def test_exhaustive_small_even_integer_loops(self):
        for n in (2, 4, 6):
            for values in itertools.product(range(-1, 2), repeat=n):
                report = phase_pairs.audit({"values": list(values)})
                M, d, pair, ad, apair = brute(values)
                self.assertEqual((report["M"], report["d"], report["worst_pair"]),
                                 (M, d, list(pair)))
                self.assertEqual((report["all_pair_min"], report["closest_pair"]),
                                 (ad, list(apair)))
                self.assertEqual(report["d_le_M"], d <= M)

    def test_exact_fit_has_a_finite_noise_threshold(self):
        report = phase_pairs.audit({"values": [3, 1, -3, -1]})
        self.assertEqual(report["all_pair_min"], 2)
        self.assertEqual(report["d_over_2"], 1)
        self.assertEqual(report["worst_pair"], [1, 3])
        self.assertEqual(report["midpoint"], 0)
        self.assertEqual(phase_pairs.audit({"values": list(range(4096))})["d"], 2048)

    def test_bad_input_and_cli(self):
        for data in ({}, {"values": [1]}, {"values": [1, 2, 3]},
                     {"values": [True, 1]}, {"values": ["1/0", 1]},
                     {"values": ["1e99999999", 2]}, {"values": [1.0, 2]}):
            with self.assertRaises(ValueError):
                phase_pairs.audit(data)
        cli = Path(__file__).with_name("phase_pairs.py")
        proc = subprocess.run([sys.executable, "-B", str(cli)],
                              input=json.dumps({"values": ["0", "1/2"]}),
                              text=True, capture_output=True, check=False)
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(json.loads(proc.stdout)["d"], "1/2")
        proc = subprocess.run([sys.executable, "-B", str(cli)], input="{}",
                              text=True, capture_output=True, check=False)
        self.assertEqual(proc.returncode, 2)


if __name__ == "__main__":
    unittest.main()
