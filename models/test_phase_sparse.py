"""Independent checks on sparse read schedules and cyclic reference drift."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from .phase_sparse import first_four, cyclic_accuracy, phase_rows
    from .test_phase_drift import rank, sign_pattern_mass
else:
    from phase_sparse import first_four, cyclic_accuracy, phase_rows
    from test_phase_drift import rank, sign_pattern_mass


class SparseTests(unittest.TestCase):
    def test_search(self):
        for k in range(3, 21):
            self.assertIsNone(first_four(k, 2*k+1))
            times, coeffs = first_four(k, 2*k+2)
            self.assertEqual(times, (0, k, 2*k+1, 2*k+2))
            self.assertEqual(coeffs, (-1, 2, -2, 1))
            rows = [v+(1, t) for t, v in enumerate(phase_rows(k, times[-1]))]
            self.assertEqual(rank([rows[i] for i in times]), 3)
            self.assertEqual(rank([rows[-1-i] for i in times]), 4)
            for col in zip(*(rows[i] for i in times)):
                self.assertEqual(sum(a*b for a, b in zip(col, coeffs)), 0)

    def test_early_sets(self):
        for k in range(3, 8):
            rows = [v+(1, t) for t, v in enumerate(phase_rows(k, 2*k+1))]
            for sub in combinations(rows, 4):
                self.assertEqual(rank(sub), 4)

    def test_sign_probability(self):
        for minus in range(5):
            self.assertEqual(sign_pattern_mass(4, minus), (1+(-1)**minus*F(1, 3))/16)

    def test_cyclic(self):
        for k, q in [(3, 2), (3, 4), (4, 3), (4, 6), (5, 4), (6, 5), (7, 3)]:
            fwd, rev = Counter(), Counter()
            for w in product(range(q), repeat=k):
                x = list(w)
                for _ in range(2):
                    x.append((1+sum(x[-k:]))%q)
                for a, b in product(range(q), repeat=2):
                    fwd[tuple((x[t]+a+t*b)%q for t in (0,k,k+1))] += 1
                    rev[tuple((x[-1-t]+a+t*b)%q for t in (0,k,k+1))] += 1
            self.assertEqual(1-F(sum((fwd & rev).values()), 2*q**(k+2)), cyclic_accuracy(k, q))
