"""Exact binomial bounds and independent comparison with cyclic histograms."""
from fractions import Fraction as F
import unittest
from atlas.test_arrow_period import orbit, cyclic, reference


def fits(r, n):
    """Probability r independent words fit in n bits."""
    j = n-11*r
    if j < 0:
        return F(0)
    if j >= r:
        return F(1)
    if 2*j >= r:
        return 1-fits(r, 11*r+r-j-1)
    total = term = 1
    for i in range(j):
        term = term*(r-i)//(i+1)
        total += term
    return F(total, 2**r)


def bounds(k, n, g):
    lower = fits(k+g, n-21) - F(23, 2**(g+1))
    upper = fits(k-1, n-4)
    return max(F(0), lower), upper


class Budget(unittest.TestCase):
    def test_histograms(self):
        for k in range(1, 9):
            s = orbit(k)
            for n in (11*k+2, 11*k+3, 12*k+6, 14*k+4):
                a = cyclic(s, n)
                b = reference((n+9)//11, n)
                total = sum(b.values())
                tv = sum(max(F(0), F(c, total)-F(a[w], len(s)))
                         for w, c in b.items())
                lo, hi = bounds(k, n, 6)
                self.assertLessEqual(lo, tv)
                self.assertLessEqual(tv, hi)
                self.assertEqual(tv == 0, n <= 11*k+2)

    def test_small_lower_nonzero(self):
        self.assertEqual(bounds(1, 12*9+21, 8)[0], F(489, 512))

    def test_large(self):
        self.assertLess(bounds(10000, 114870, 12)[1], F(1, 100))
        self.assertGreater(bounds(10000, 115300, 12)[0], F(99, 100))


if __name__ == '__main__':
    unittest.main()
