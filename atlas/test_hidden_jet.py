"""Exact coefficient and curvature checks for the hidden polynomial."""
from fractions import Fraction as Q
import unittest


def expand(samples, k, target, slope):
    p = [-target*slope, slope]
    for a in samples:
        for _ in range(k):
            p = [(lo-a*hi)/(target-a) for lo, hi in zip([0]+p, p+[0])]
    return p


def derivatives(p, x, n):
    for _ in range(n):
        yield sum(c*x**i for i, c in enumerate(p))
        p = [i*c for i, c in enumerate(p)][1:]


def curvature(x, slope):
    # Orthogonal projection off the only tangent with a vertical component.
    tangent = (1, 0, x, 0)
    vertical = (0, 0, 1, 0)
    norm2 = sum(t*t for t in tangent)
    normal = [v-x*t/norm2 for v, t in zip(vertical, tangent)]
    assert sum(t*n for t, n in zip(tangent, normal)) == 0
    return (sum(n*n for n in normal)-slope**2)/norm2


class HiddenJet(unittest.TestCase):
    def test_exact_agreement(self):
        for xs in [[], [0], [0, 0, Q(-1,3), Q(1,7), 4]]:
            for k in [3, 5, 8]:
                x = Q(1,101)
                p = expand(xs, k, x, Q(1))
                for a in xs:
                    self.assertEqual(list(derivatives(p, a, k)), [0]*k)
                value, slope = derivatives(p, x, 2)
                self.assertEqual((value, slope), (0, 1))
                self.assertGreater(curvature(x, 0), 0)
                self.assertLess(curvature(x, slope), 0)

    def test_large_negative_near_origin(self):
        x = Q(1,10**8)
        xs = [0, 1, -1, 2*x]
        p = expand(xs, 6, x, Q(10**6))
        for a in xs:
            self.assertEqual(list(derivatives(p, a, 6)), [0]*6)
        value, slope = derivatives(p, x, 2)
        self.assertEqual(value, 0)
        self.assertLess(curvature(x, slope), -10**11)
