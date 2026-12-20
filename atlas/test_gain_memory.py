"""Exact Fraction checks for recovering the latest three bits under growing gain."""
from fractions import Fraction
from itertools import product
import unittest

EPS = Fraction(1, 100)
RS, ONES = [Fraction(1, 100)], [Fraction(0)]
for _ in range(13):
    ONES.append((ONES[-1] + 2 * RS[-1]) / 3)
    RS.append(RS[-1] * (2 - RS[-1]))


def run(word, noise=Fraction(0)):
    x = Fraction(0)
    for r, bit in zip(RS, word):
        x = (x + 2 * r * bit) / 3 + noise
    return x


class GainMemoryTest(unittest.TestCase):
    def test_formula_matches_enumeration(self):
        for n in range(3, 10):
            ordered = sorted((run(w), w) for w in product((0, 1), repeat=n))
            self.assertTrue(all(a < b for (a, _), (b, _) in zip(ordered, ordered[1:])))
            self.assertTrue(ordered[0][0] == 0 and ordered[-1][0] == ONES[n])
            enum_gap = min(b - a for (a, u), (b, v) in zip(ordered, ordered[1:]) if u[-3:] != v[-3:])
            gap = min((2 * RS[n - j] - ONES[n - j]) / 3**j for j in (1, 2, 3))
            self.assertTrue(enum_gap == gap, f"mismatch at n={n}")

    def test_gap_vs_noise_bound_and_first_safe(self):
        self.assertTrue(all(0 < r < 1 for r in RS))
        safe = []
        for n in range(3, 14):
            terms = [(2 * RS[n - j] - ONES[n - j]) / 3**j for j in (1, 2, 3)]
            gap, j = min((t, i) for i, t in enumerate(terms, 1))
            u, v = (1,) * (n - j) + (0,) * j, (0,) * (n - j) + (1,) + (0,) * (j - 1)
            bound = Fraction(3, 100) * (1 - Fraction(1, 3**n))
            self.assertTrue(gap > 0 and run(v) - run(u) == gap, f"witness n={n}")
            self.assertTrue(run(v, -EPS) - run(u, EPS) == gap - bound, f"noise n={n}")
            if gap > bound:
                safe.append(n)
            else:
                self.assertTrue(gap < bound, f"boundary n={n}")
        self.assertEqual((safe[0], safe), (10, [10, 11, 12, 13]))


if __name__ == "__main__":
    unittest.main()
