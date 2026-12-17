from fractions import Fraction as F
from itertools import product
from math import factorial
import unittest

if __package__:
    from . import square_moments, square_rates as rates
else:
    import square_moments, square_rates as rates


class RateTests(unittest.TestCase):
    def test_original_law(self):
        xs = (F(-3, 5), F(1, 4), F(0))
        rows = [(F(1, 3), F(1, 3), (1-x*x)/36) for x in xs]
        for word in product((0, 1), repeat=5):
            self.assertEqual(rates.probability(rows, word), square_moments.probability(xs, word))

    def test_threshold(self):
        for d in range(1, 7):
            a, b = rates.block(d), rates.block(d, True)
            self.assertEqual(tuple(map(sum, zip(*a)))[:2], (1, 1))
            for word in product((0, 1), repeat=d):
                self.assertEqual(rates.probability(a, word), rates.probability(b, word))
            witness = (1, 1)+(0,)*(d-1)
            self.assertNotEqual(rates.probability(a, witness), rates.probability(b, witness))
            for rows in (a, b):
                q, w, z = zip(*rows)
                def prefix(word):
                    return rates.probability(rows, word)
                self.assertEqual(rates.recover(q, w, prefix), z)
                for (j,k), val in rates.moments(prefix, d+1).items():
                    self.assertEqual(val, sum(u**j*v*t**k for u,v,t in rows))

    def test_countable_blocks(self):
        previous = 1
        for d in range(1, 10):
            a, b = rates.block(d, infinite=True), rates.block(d, True, True)
            self.assertLess(a[-1][0], previous)
            previous = a[0][0]
            self.assertEqual(sum(w for q,w,z in a), F(1, 2**d))
            for word in ((1,)*d, (0,)*d, (1, 1)+(0,)*(d-2) if d>=2 else (0,)):
                self.assertEqual(rates.probability(a, word), rates.probability(b, word))
            witness = (1, 1)+(0,)*(d-1)
            base = a[0][0]
            gap = F(1, 2**d)*base**2/16 * (base/d)**(d-1)*factorial(d-1)/2**(d-1)
            if d > 1:
                gap /= 2
            self.assertEqual(abs(rates.probability(a, witness)-rates.probability(b, witness)), gap)

    def test_first_visible_distance_bound(self):
        for d in (2, 3, 4, 8):
            a, b = rates.block(d, infinite=True), rates.block(d, True, True)
            bound = F(1, 2**d)*(2*a[-1][0])**(d+1)
            if d == 8:
                self.assertLess(3*10**22*bound, 1)
            else:
                tv = sum(abs(rates.probability(a, w)-rates.probability(b, w))
                         for w in product((0, 1), repeat=d+1))/2
                self.assertTrue(0 < tv <= bound)

    def test_duplicate_rates(self):
        with self.assertRaises(ValueError):
            rates.recover([F(1, 2)]*2, [F(1, 2)]*2, lambda _: 1)
