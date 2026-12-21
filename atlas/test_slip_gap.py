"""Independent exact checks in units of b, with lifts in turns."""
from fractions import Fraction as Q
from itertools import product
import unittest


class SlipGap(unittest.TestCase):
    def test_quantized(self):
        for s, k, l in product((-1, 1), range(-18, 19), range(-18, 19)):
            x, y = Q(s, 3)+k, Q(-s, 3)+l
            excess = 3*x*x + (x-2*y)**2 - Q(4, 3)
            self.assertGreaterEqual(excess, 0)
            self.assertEqual(excess % 4, 0)
            self.assertEqual(excess == 0, (k, l) in [(0, 0), (-s, 0), (0, s)])

    def test_first_violation(self):
        # Long, long, then short forever.
        t = [Q(-2, 3), Q(2, 3), Q(1, 3), Q(-1, 3), Q(1, 3)]
        excess = [3*x*x + (x-2*y)**2 - Q(4, 3) for x, y in zip(t, t[1:])]
        self.assertEqual(excess, [4, 0, 0, 0])

    def test_noisy_halfway(self):
        # Two sites, piecewise-linear paths. Test both extremes of a
        # readout error of 45 degrees whenever the sufficient bound holds.
        for k, l in [(0, 0), (-1, 0), (0, 1)]:
            x, y = Q(1, 3)+k, Q(-1, 3)+l
            for a, b in product(range(-6, 7), repeat=2):
                u, v = Q(a, 64), Q(b, 64)
                r = (x-2*y)/2+u-2*v
                spend = 4*(3*u*u + 3*v*v + (u-2*v)**2)
                self.assertGreaterEqual(spend, Q(32, 5)*(u-2*v)**2)
                if spend < Q(1, 10):
                    for err in [Q(-1, 8), Q(1, 8)]:
                        dist = abs((r+err+Q(1, 2)) % 1-Q(1, 2))
                        self.assertEqual(dist < Q(1, 4), k == -1)
