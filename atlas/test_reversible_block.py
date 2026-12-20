"""Verify reversible phase-dependent block counters and noninjective pulse contrast."""
from itertools import permutations, product
from math import factorial, gcd
import unittest


def return_period(table, D, s0, c0):
    s, c = s0, c0
    for step in range(1, len(table[0]) * D + 1):
        s, c = table[c][s], (c + 1) % D
        if (s, c) == (s0, c0):
            return step
    return None


class ReversibleBlockTest(unittest.TestCase):
    def test_exhaustive_permutation_tables(self):
        checked = 0
        for D in range(1, 4):
            for q in range(1, 4):
                for table in product(permutations(range(q)), repeat=D):
                    checked += 1
                    for s0 in range(q):
                        for c0 in range(D):
                            period = return_period(table, D, s0, c0)
                            self.assertIsNotNone(period)
                            self.assertLessEqual(period, q * D)
                            self.assertEqual(period % D, 0)
        expected = sum(factorial(q) ** D for D in range(1, 4) for q in range(1, 4))
        self.assertEqual(checked, expected)

    def test_reversible_block_construction(self):
        for D in range(1, 13):
            for P in range(1, 13):
                q = P // gcd(P, D)
                table = [tuple((s + (c == D - 1)) % q for s in range(q)) for c in range(D)]
                for row in table:
                    self.assertEqual(sorted(row), list(range(q)))
                qstate, phase, seen, first_return = 0, 0, set(), None
                for t in range(2 * q * D):
                    self.assertEqual(phase, t % D)
                    self.assertEqual((qstate * D + phase) % P, t % P)
                    seen.add(qstate)
                    qstate, phase = table[phase][qstate], (phase + 1) % D
                    if first_return is None and (qstate, phase) == (0, 0):
                        first_return = t + 1
                self.assertEqual(seen, set(range(q)))
                self.assertEqual(first_return, q * D)

    def test_noninjective_one_time_pulse_contrast(self):
        noninjective = (1, 1)
        self.assertLess(len(set(noninjective)), len(noninjective))
        for D in range(1, 4):
            table = [noninjective] * D
            self.assertIsNone(return_period(table, D, 0, 0))
            s, c, out = 0, 0, []
            for _ in range(2 * D + 1):
                out.append(1 if s == 0 else 0)
                s, c = table[c][s], (c + 1) % D
            self.assertEqual(out, [1] + [0] * (2 * D))
            for rev in product(permutations(range(2)), repeat=D):
                self.assertLessEqual(return_period(rev, D, 0, 0), 2 * D)


if __name__ == "__main__":
    unittest.main()
