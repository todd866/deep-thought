"""Exact Fraction Gauss-curvature checks for the Gaussian mean lift."""
from fractions import Fraction
import unittest

from atlas.fisher_sweep import sweep

F = Fraction


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def vsum(terms):
    return tuple(sum((c * v[i] for c, v in terms), F(0)) for i in range(len(terms[0][1])))


def mean_vec(x, y, zs, quads, couple_z=True):
    out = [x, y, (x * x + y * y) / 2]
    for z, (a, b, c) in zip(zs, quads):
        q = (a * x * x + 2 * b * x * y + c * y * y) / 2
        out.extend((z, (z + q) if couple_z else q))
    return tuple(out)


def expected_k(quads):
    return F(1) + sum(((F(a) * F(c) - F(b) ** 2) / 2 for a, b, c in quads), F(0))


def gauss_k_xy(quads, fixed_z=None, h=F(1, 2), couple_z=True):
    qs = tuple(tuple(F(v) for v in q) for q in quads)
    zs = None if fixed_z is None else tuple(F(v) for v in fixed_z)
    base = (F(0),) * (2 + len(qs) if zs is None else 2)

    def at(*deltas):
        p = list(base)
        for idx, step in deltas:
            p[idx] += step
        return mean_vec(p[0], p[1], p[2:] if zs is None else zs, qs, couple_z=couple_z)

    c1, c2, c4 = F(1, 2) / h, F(1) / (h * h), F(1, 4) / (h * h)
    tangents = [vsum(((c1, at((k, h))), (-c1, at((k, -h))))) for k in range(len(base))]
    f0 = at()
    f_xx = vsum(((c2, at((0, h))), (-2 * c2, f0), (c2, at((0, -h)))))
    f_yy = vsum(((c2, at((1, h))), (-2 * c2, f0), (c2, at((1, -h)))))
    f_xy = vsum(((c4, at((0, h), (1, h))), (-c4, at((0, h), (1, -h))),
                 (-c4, at((0, -h), (1, h))), (c4, at((0, -h), (1, -h)))))
    basis = []
    for u in tangents:
        for b, bb in basis:
            u = vsum(((F(1), u), (-dot(u, b) / bb, b)))
        if uu := dot(u, u):
            basis.append((u, uu))

    def normal(w):
        for b, bb in basis:
            w = vsum(((F(1), w), (-dot(w, b) / bb, b)))
        assert all(dot(w, t) == 0 for t in tangents)
        return w

    ii_xx, ii_yy, ii_xy = normal(f_xx), normal(f_yy), normal(f_xy)
    fx, fy = tangents[0], tangents[1]
    return (dot(ii_xx, ii_yy) - dot(ii_xy, ii_xy)) / (dot(fx, fx) * dot(fy, fy) - dot(fx, fy) ** 2)


class FisherLiftTest(unittest.TestCase):
    def test_sweep(self):
        rows = {d: values for d, *values in sweep()}
        for d in (2, 3, 4, 5):
            saddle = (0, F(1, 32), 0)
            bowl = (F(1, 32), 0, F(1, 32))
            n = d - 2
            choices = ([saddle]*n, [bowl]*n, [(0,0,0)]*n, [saddle,bowl,saddle][:n])
            self.assertEqual(rows[d], [gauss_k_xy(q) for q in choices])
        self.assertEqual(rows[2050], [0, 2, 1, 1])
        self.assertEqual(rows[1048576], [F(-523263,1024), F(525311,1024), 1, 1])

    def test_mixed_only_b1_dimensions(self):
        for d in range(6):
            quads = [(0, 1, 0)] * d
            self.assertEqual(gauss_k_xy(quads), F(1) - F(d, 2))
            self.assertEqual(gauss_k_xy(quads), expected_k(quads))
        self.assertEqual(gauss_k_xy([(0, 1, 0)] * 3, h=F(2, 7)), F(-1, 2))

    def test_independent_controls(self):
        for d in range(1, 6):
            self.assertEqual(gauss_k_xy([(0, 0, 0)] * d), F(1))
        for quads in ([(3, 0, 0)], [(0, 0, -5)], [(1, 2, 4)], [(9, -6, 4), (4, 2, 1)]):
            self.assertEqual(gauss_k_xy(quads), F(1))
        curved = [(2, 1, 3), (0, 2, 0)]
        self.assertEqual(gauss_k_xy(curved + [(0, 0, 0)] * 3), gauss_k_xy(curved))
        self.assertEqual(gauss_k_xy([(0, 1, 0)], couple_z=False), F(0))
        self.assertEqual(gauss_k_xy([(2, 1, 3)], couple_z=False), F(6))

    def test_arbitrary_signs(self):
        cases = ([(-2, 1, -3)], [(1, 0, -2)], [(F(1, 2), F(-3, 4), F(2, 3))],
                 [(-1, 2, 3), (2, -1, 5)], [(-1, -2, 3), (F(-3, 2), F(1, 3), F(4, 5))])
        signs = set()
        for quads in cases:
            k = gauss_k_xy(quads)
            self.assertEqual(k, expected_k(quads))
            self.assertEqual(gauss_k_xy([(-a, -b, -c) for a, b, c in quads]), k)
            self.assertEqual(gauss_k_xy([(c, -b, a) for a, b, c in quads]), k)
            signs.add((k > 0) - (k < 0))
        self.assertEqual(signs, {-1, 0, 1})

    def test_fixed_z_slice_differs(self):
        cases = ([(0, 1, 0)], [(0, 1, 0)] * 2, [(2, 0, 2)],
                 [(F(-1, 2), F(3, 2), F(4, 3)), (2, -1, 3)])
        for quads in cases:
            k_full = gauss_k_xy(quads)
            k_zero = gauss_k_xy(quads, fixed_z=(0,) * len(quads))
            k_shift = gauss_k_xy(quads, fixed_z=tuple(range(1, len(quads) + 1)))
            self.assertEqual(k_full, expected_k(quads))
            self.assertEqual(k_zero, 2 * k_full - 1)
            self.assertEqual(k_shift, k_zero)
            self.assertNotEqual(k_zero, k_full)
        self.assertEqual(gauss_k_xy([(1, 2, 4)], fixed_z=(0,)), F(1))
