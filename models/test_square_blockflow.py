from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from models.square_blockflow import SIGNS, completion, laws


def axes():
    for p, q, r in [(0, 1, 1), (3, 4, 5), (5, 12, 13)]:
        for x, u in [(p, q), (q, p)]:
            for a, b in SIGNS:
                yield F(a*x, r), F(b*u, r)


class TransportTest(TestCase):
    def test_completion(self):
        for first, second in product(set(axes()), repeat=2):
            d, t = laws(first, second, -1)
            minus, plus = completion(d, t)
            for sign, law in ((-1, minus), (1, plus)):
                for col in zip(*law):
                    self.assertGreaterEqual(min(col), 0)
                    self.assertEqual(sum(col), 1)
                for a in range(4):
                    self.assertEqual(sum(law[a])/4, F(1,4)+sign*t[a])
            for a, k in product(range(4), repeat=2):
                self.assertEqual((minus[a][k]+plus[a][k])/2, d[a][k])

    def test_cuts(self):
        for first, second in product(set(axes()), repeat=2):
            d, t = laws(first, second, 1)
            for f in product((-1, 1), repeat=4):
                diag = sum(abs(sum(x*y for x,y in zip(f, col))) for col in zip(*d))/4
                offset = abs(sum(x*y for x,y in zip(f, t)))
                self.assertLessEqual(diag + offset, 1)

    def test_feedback_breaks_completion(self):
        # Observable (3 Z + 4 XX)/5. Split each binary outcome into two labels.
        d = [[(5+a*3*i)*F(1,20) for i,j in SIGNS] for a,b in SIGNS]
        t = [F(a,5) for a,b in SIGNS]
        with self.assertRaises(ValueError):
            completion(d,t)
