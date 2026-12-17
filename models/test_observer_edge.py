"""Exact controls for a strict threshold of 1/2 and uniform additive noise."""
from fractions import Fraction as F
from itertools import product
import unittest


def fire(z, r):
    if r == 0:
        return int(z > F(1, 2))
    return min(1, max(0, (z + r - F(1, 2))/(2*r)))


class Edge(unittest.TestCase):
    def test_boundary(self):
        for i in range(-32, 33):
            z = F(i, 32)
            self.assertEqual(fire(z, F(1, 2)), max(z, 0))
            self.assertEqual(fire(z, F(1, 2))+fire(-z, F(1, 2)), abs(z))
        self.assertEqual(fire(0, F(3, 4)), F(1, 6))
        self.assertEqual(fire(F(1, 4), F(1, 4)), 0)
        self.assertEqual(fire(F(1, 2), 0), 0)

    def test_sign_moments(self):
        for x in [(1,), (F(3, 5), F(4, 5)), (F(1, 2),)*4, (F(1, 3),)*9]:
            scores = [sum(a*b for a,b in zip(x, s)) for s in product((-1, 1), repeat=len(x))]
            self.assertEqual(sum(z*z for z in scores), len(scores))
            self.assertLessEqual(sum(z**4 for z in scores), 3*len(scores))
            self.assertGreaterEqual(4*sum(map(abs, scores)), len(scores))

    def test_hidden_polarity(self):
        # At r=1 an independent symmetric direction forgotten after each
        # draw can erase all evidence. Repeat the SAME direction to see it.
        p = fire(0, F(1))
        a, b = (fire(z, F(1)) for z in (F(1, 8), F(-1, 8)))
        self.assertEqual((a+b)/2, p)
        self.assertGreater((a*a+b*b)/2, p*p)

    def test_likelihood_second_moment(self):
        for p, q in product((F(1, 6), F(1, 4)), (0, F(1, 2), 1)):
            self.assertEqual(q*q/p + (1-q)**2/(1-p), 1 + (q-p)**2/(p*(1-p)))


if __name__ == "__main__":
    unittest.main()
