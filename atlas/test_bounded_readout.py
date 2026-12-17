import unittest
from fractions import Fraction as Q
from math import comb, factorial

from atlas.bounded_readout import ball, invert, reconstruct
from atlas.test_speed_moments import direct


class BoundedReadout(unittest.TestCase):
    def test_exact_inverse(self):
        for speeds in ([0, 1, -2, 4], [3], [0, 0], [1, -1, 2]):
            c = list(map(ball, direct(speeds, 8)[::2]))
            for j, m in enumerate(invert(c, 4)):
                self.assertEqual(m, ball(sum(Q(v*v, 16)**j for v in speeds)/len(speeds)))

    def test_certified_grid(self):
        speeds = [0, 1, -2, 4]
        k, h = 4, Q(1, 10**25)
        derivatives = direct(speeds, k)
        # Bound the omitted Taylor remainder by the same derivative majorant.
        error = (6+4*k*h)**(2*k+2)*(2*k*h)**(2*k+1)
        samples = [sum(d*(i*h)**r/factorial(r) for r, d in enumerate(derivatives))
                   + (-1)**i*error for i in range(2*k+1)]
        weights, tv = reconstruct(samples, h, 2*error, 4)
        ideal = [sum(comb(k, j)*Q(v*v, 16)**j*(1-Q(v*v, 16))**(k-j)
                     for v in speeds)/len(speeds) for j in range(k+1)]
        self.assertEqual(sum(weights), 1)
        self.assertGreaterEqual(min(weights), 0)
        self.assertLessEqual(sum(abs(x-y) for x, y in zip(weights, ideal))/2, tv)
        self.assertLess(tv, Q(1, 100))

    def test_clipping(self):
        weights, tv = reconstruct([2, 2, 2, 2, 3], 1, 1, 2)
        self.assertEqual(sum(weights), 1)
        self.assertGreaterEqual(min(weights), 0)
        self.assertEqual(tv, 1)
