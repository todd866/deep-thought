"""Exact Fraction checks for six-bin gain sensing on unclocked three-bit memory."""
from fractions import Fraction
import unittest

from atlas.test_unclocked_memory import RS, interval, SUFFIXES, run

ANCHORS = (11, 12, 13, 14, 15, 18)
EDGES = tuple((RS[a] + RS[b]) / 2 for a, b in zip(ANCHORS, ANCHORS[1:]))
E = (RS[18] - RS[15]) / 2
EPS = Fraction(1, 100)


def possible_bins(r, err=E):
    lo, hi = r - err, r + err
    return [b for b in range(6) if (b == 0 or EDGES[b - 1] < hi) and (b == 5 or lo < EDGES[b])]


class GainSensorTest(unittest.TestCase):
    def test_six_bin_open_error_separates_suffixes(self):
        self.assertEqual(len(EDGES), 5)
        self.assertTrue(all(a < b for a, b in zip(EDGES, EDGES[1:])) and E > 0)
        by_bin = {b: [] for b in range(6)}
        for n in range(11, 37):
            bins = possible_bins(RS[n])
            self.assertTrue(bins)
            for b in bins:
                by_bin[b].append(n)
        self.assertEqual(
            by_bin,
            {0: [11], 1: [12], 2: [13], 3: [14], 4: [15, 16, 17], 5: list(range(16, 37))},
        )
        for b, ages in by_bin.items():
            env = sorted(
                (min(interval(n, s)[0] for n in ages), max(interval(n, s)[1] for n in ages))
                for s in SUFFIXES
            )
            self.assertTrue(all(x[1] < y[0] for x, y in zip(env, env[1:])), f"overlap in bin {b}")

    def test_uniform_rounding(self):
        def code(n, levels):
            return (RS[n] * (levels - 1) + Fraction(1, 2)) // 1
        self.assertEqual([code(n, 256) for n in range(11, 37)],
                         [243, 249, 252, 253, 254] + [255]*21)
        for levels in range(1, 129):
            self.assertEqual(code(15, levels), code(18, levels))

    def test_equality_impossibility(self):
        w15, w18 = (0,) * 12 + (1, 1, 1), (1,) * 15 + (0, 1, 1)
        c15 = Fraction(3, 2) * (1 - Fraction(1, 3**15))
        c18 = Fraction(3, 2) * (1 - Fraction(1, 3**18))
        err = (run(w15) - run(w18)) / (c15 + c18)
        self.assertTrue(0 < err <= EPS)
        x15, x18 = run(w15, -err), run(w18, err)
        self.assertEqual(x15, x18)
        self.assertNotEqual(w15[-3:], w18[-3:])
        lo15, hi15 = interval(15, (1, 1, 1))
        lo18, hi18 = interval(18, (0, 1, 1))
        self.assertTrue(lo15 <= x15 <= hi15 and lo18 <= x18 <= hi18)
        mid = (RS[15] + RS[18]) / 2
        self.assertEqual((RS[15] + E, RS[18] - E, EDGES[4]), (mid, mid, mid))


if __name__ == "__main__":
    unittest.main()
