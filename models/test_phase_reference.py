"""Exact tests for the matched-reference comparison and random sensor control."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_reference import bounds, continuous, direction, lattice, mix, randomized
else:
    from phase_reference import bounds, continuous, direction, lattice, mix, randomized


class ReferenceTests(unittest.TestCase):
    def test_crossed_controls(self):
        self.assertEqual(continuous(), (F(1, 2), F(1, 4), F(1, 4)))
        self.assertEqual(direction(continuous()), F(7, 12))
        self.assertEqual(direction(lattice(4)), F(61, 120))
        self.assertEqual(direction((F(1), F(0), F(0))), F(5, 6))
        self.assertEqual(direction((F(1, 3),)*3), F(1, 2))

    def test_alias_and_intervention(self):
        for k in (4, 7, 10, 13):
            law = lattice(k)
            self.assertEqual(law, mix(continuous(), F(2, k*(k+1))))
            ceiling, target = bounds(k)
            self.assertEqual(law[0], target)
            self.assertEqual(randomized(k)[0], ceiling)
            self.assertLess(ceiling, target)
            for j in range(k):
                self.assertEqual(lattice(k, F(3*j, k)), law)

    def test_unknown_continuous_slope(self):
        for k in (4, 7, 10):
            for j in range(-5, 18):
                shift = F(j, 13)
                p = randomized(k, shift)
                self.assertEqual(p, mix(continuous(k*shift), F(1, k**3)))
                self.assertLessEqual(p[0], bounds(k)[0])

    def test_counting_identity(self):
        for k in (4, 7, 10, 13):
            for n in range(-2*k, 2*k):
                counts = Counter(((n+3*j)//k)%3 for j in range(k))
                self.assertEqual(counts, Counter({r: k//3+int(r==n%3) for r in range(3)}))
            # Cancellation across the k branches of the fractional affine map.
            for a, v in product((F(1, 11), F(3, 11), F(8, 11)), repeat=2):
                lo = int(v < a)
                records = Counter()
                for i in range(lo, lo+k):
                    b = (i+v-a)/k
                    self.assertTrue(0 <= b < 1)
                    records[((a+(k+1)*b)//1 - 2*i)%3] += 1
                extra = ((k+1)*v-a)//1
                self.assertEqual(records, Counter({r: k//3+int(r==extra%3) for r in range(3)}))

    def test_width_restriction(self):
        for k in (1, 2, 3, 5, 6):
            with self.assertRaises(ValueError):
                bounds(k)
