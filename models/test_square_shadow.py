"""Direct checks of the dimension witness, including complementary cuts."""
from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

if __package__:
    from .square_shadow import margin, swap_margin
    from .test_square_veto import marginal
else:
    from square_shadow import margin, swap_margin
    from test_square_veto import marginal


class ShadowTest(unittest.TestCase):
    def test_intervals(self):
        args = [(F(3, 5), F(3, 5)), F(3, 50), [F(3, 25)]*3, [F(57, 100)]*3]
        self.assertEqual(margin([2]*3, *args), -F(31, 400)*F(9, 25))
        self.assertGreater(margin([3]*3, *args), 0)
        args[0] = (F(59, 100), F(61, 100))
        self.assertGreater(margin([2]*3, *args), 0)

    def test_boundary(self):
        exact = [(1, 1), 0, [0]*3, [1]*3]
        self.assertEqual(margin([3]*3, *exact), 0)
        self.assertEqual(margin([2, 2, 10**6], *exact), -F(1, 10**6))
        with self.assertRaises(ValueError):
            margin([2]*3, (0, 1), 0, [0]*3, [1]*3)
        with self.assertRaises(ValueError):
            margin([2]*3, (1, 1), 0.0, [0]*3, [1]*3)

    def test_swap_expansion(self):
        rng = Random(812)
        for dims in [(2, 2, 2, 2), (5, 2, 2, 3), (3, 2, 3, 4)]:
            basis = list(product(*(range(d) for d in dims)))
            for _ in range(4):
                words = rng.sample(basis, 8)
                p = {x: rng.choice([-1, 1]) for x in words}
                q = {x: p[x]*(1 if i < 4 else -1) for i, x in enumerate(words)}
                h, l = {}, {}
                for s in range(16):
                    a, b = marginal(p, s), marginal(q, s)
                    h[s] = F(sum(a[k]*b[k] for k in a), 64)
                    l[s] = F(sum((a[k]-b[k])**2 for k in a.keys() | b.keys()), 128)
                shadow = sum((-1)**((s & 14).bit_count())*h[s] for s in range(16))
                self.assertGreaterEqual(shadow, 0)
                self.assertEqual(shadow, 1+l[14]-l[1]+sum(
                    l[1|i]-l[14^i]+h[15^i]-h[i] for i in (2, 4, 8)))
                for j in (1, 2, 3):
                    i = 1 << j
                    self.assertGreaterEqual(h[i]+l[i]/2, F(1, dims[j]))
                    for k in range(1, j):
                        self.assertGreaterEqual(l[i | (1 << k)],
                                                l[i]/dims[k]+l[1 << k]/dims[j])

    def test_swap_margins(self):
        args = [F(37, 100), F(1, 100), [F(1, 100)]*3, [F(57, 100)]*3]
        self.assertEqual(swap_margin([2]*3, *args), -F(97, 10000))
        self.assertGreater(swap_margin([3]*3, *args), 0)
        # Form actual nonorthogonal branches from the ternary code.
        p = {(a, x, (x+a) % 3, (x+2*a) % 3): 1
             for a, x in product(range(2), range(3))}
        r = {x: 2+(-1)**x[0] for x in p}
        u = {x: 1+2*(-1)**x[0] for x in p}
        def j(s):
            a, b = marginal(r, s), marginal(u, s)
            return F(sum((a[k]-b[k])**2 for k in a.keys() | b.keys()), 2*30**2)
        values = [j(15), j(14), [j(i) for i in (3, 5, 9)], [F(3, 5)]*3]
        self.assertEqual(swap_margin([3]*3, *values), 0)
        self.assertEqual(swap_margin([2]*3, *values), -F(9, 50))
