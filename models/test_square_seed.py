from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_seed as seed
else:
    import square_seed as seed


class SeedTests(unittest.TestCase):
    def test_no_seed(self):
        for n, bound in ((1, 0), (2, 0), (3, 2)):
            self.assertEqual(max(map(min, seed.profiles(n))), bound)

    def test_menus(self):
        self.assertEqual(seed.certify(2, 1, 4, 4), 2)
        self.assertEqual(seed.certify(3, 2, 7, 9), 9)

    def test_three_choice_construction(self):
        for x in (F(i, 12) for i in range(-11, 12)):
            p = (1+x)/4
            actual = ((4-2*p)*(1-x)/(3-x)+(3+2*p)*(1+x)/(3+x))/7
            self.assertEqual(actual, (21-5*x*x)/(7*(9-x*x)))
            self.assertGreaterEqual(actual, F(2, 7))

    def test_hidden_start(self):
        for l, r in product((F(0), F(2, 5), F(-3, 4)), repeat=2):
            p = [(1+z)/4 for z in (l, -l, r, -r)]
            direct = {}
            for i, j in product((0, 1), repeat=2):
                direct[i, j] = sum((p[t] if i else 1-p[t]) *
                                   (p[t ^ i] if j else 1-p[t ^ i])
                                   for t in range(4))/4
            self.assertEqual(direct, seed.hidden_law(l, r))
        self.assertEqual(seed.hidden_law(F(3, 10), F(4, 10)), seed.hidden_law(F(1, 2), 0))
