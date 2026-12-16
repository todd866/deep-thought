"""Check the noisy-label construction independently of the proposed converse."""
from itertools import product
from fractions import Fraction as F
import unittest

if __package__:
    from .square_noise import distribution, predicted, score
else:
    from square_noise import distribution, predicted, score


class NoiseTests(unittest.TestCase):
    def test_full_distribution(self):
        for t in (0, 0.25, 40/51, 0.786, 0.9, 1):
            self.assertAlmostEqual(score(t), predicted(t))
            for i, j in product(range(3), repeat=2):
                law = distribution(t, i, j)
                self.assertAlmostEqual(sum(law.values()), 1)
                self.assertGreaterEqual(min(law.values()), -1e-15)
                for side, triple in product(range(2), product(range(2), repeat=3)):
                    marginal = sum(p for pair, p in law.items() if pair[side] == triple)
                    self.assertAlmostEqual(marginal, 0.25 if sum(triple)%2 == side else 0)

    def test_threshold(self):
        t = 1 - 2*F(11, 102)
        self.assertEqual(1+t+t*t, (F(7, 3)-t)**2)
        self.assertAlmostEqual(score(float(t)), 8/9)
        self.assertLess(score(0.78), 8/9)
        self.assertLess(score(0.786, retune=False), 8/9)
        self.assertGreater(score(0.786), 8/9)

    def test_signed_shift(self):
        for x, y, z in product(range(-2, 3), repeat=3):
            for t in (F(0), F(40, 51), F(1)):
                for a, b in ((1, t), (t, 1)):
                    self.assertEqual((a*x+b*y)**2+(a*y+b*z)**2+(a*z-b*x)**2,
                                     (1+t+t*t)*(x*x+y*y+z*z)-t*(x-y+z)**2)
