"""Exact arithmetic checks on the finite witnesses in EchoCriterion."""
from fractions import Fraction as Q
import unittest


def cancel(c, k):
    return [(u - Q(1, 5**(k+1))*v)/2
            for u, v in zip([0]+c, c+[0])]


def moment(c, order):
    return sum(v * Q(1, 5**(j*(order+1))) for j, v in enumerate(c))


class CancellationTest(unittest.TestCase):
    def test_moments(self):
        c = [Q(1)]
        for k in range(13):
            self.assertEqual(len(c), k+1)
            self.assertEqual(c[0], Q((-1)**k, 2**k * 5**(k*(k+1)//2)))
            self.assertLessEqual(max(map(abs, c)), 1)
            for order in range(k):
                self.assertEqual(moment(c, order), 0)
            self.assertNotEqual(moment(c, k), 0)
            nxt = cancel(c, k)
            for order in range(k, k+4):
                self.assertEqual(moment(nxt, order),
                                 (Q(1, 5**order)-Q(1, 5**k))*moment(c, order)/10)
            c = nxt

    def test_power_cutoff(self):
        for p, k in [(Q(1,1000), 501), (Q(1,2), 2), (Q(3,4), 1), (Q(1,5), 3)]:
            self.assertLessEqual(2*p*(k-1), 1)
            self.assertGreater(2*p*k, 1)
