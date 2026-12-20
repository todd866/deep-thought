"""Independent exact Fraction checks for global Fisher curvature away from origin."""
from fractions import Fraction
import unittest

F = Fraction


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def vsum(terms):
    return tuple(sum((c * v[i] for c, v in terms), F(0)) for i in range(len(terms[0][1])))


def mean_vec(x, y, zs, quads):
    out = [x, y, (x * x + y * y) / 2]
    for z, (a, b, c) in zip(zs, quads):
        out.extend((z, z + (a * x * x + 2 * b * x * y + c * y * y) / 2))
    return tuple(out)


def gs_basis(vecs):
    basis = []
    for u in vecs:
        for b, bb in basis:
            u = vsum(((F(1), u), (-dot(u, b) / bb, b)))
        if uu := dot(u, u):
            basis.append((u, uu))
    return basis


def proj_off(w, basis):
    for b, bb in basis:
        w = vsum(((F(1), w), (-dot(w, b) / bb, b)))
    return w


def global_fisher_k(quads, x, y, zs=None, h=F(1, 2)):
    qs = tuple(tuple(F(v) for v in q) for q in quads)
    z0 = (F(0),) * len(qs) if zs is None else tuple(F(v) for v in zs)
    base = (F(x), F(y)) + z0

    def at(*deltas):
        p = list(base)
        for idx, step in deltas:
            p[idx] += step
        return mean_vec(p[0], p[1], p[2:], qs)

    c1, c2, c4 = F(1, 2) / h, F(1) / (h * h), F(1, 4) / (h * h)
    tangents = [vsum(((c1, at((k, h))), (-c1, at((k, -h))))) for k in range(len(base))]
    fx, fy, fzs = tangents[0], tangents[1], tangents[2:]
    f0 = at()
    f_xx = vsum(((c2, at((0, h))), (-2 * c2, f0), (c2, at((0, -h)))))
    f_yy = vsum(((c2, at((1, h))), (-2 * c2, f0), (c2, at((1, -h)))))
    f_xy = vsum(((c4, at((0, h), (1, h))), (-c4, at((0, h), (1, -h))),
                 (-c4, at((0, -h), (1, h))), (c4, at((0, -h), (1, -h)))))
    z_basis = gs_basis(fzs)
    hx, hy = proj_off(fx, z_basis), proj_off(fy, z_basis)
    assert all(dot(v, tz) == 0 for v in (hx, hy) for tz in fzs)
    full_basis = gs_basis(tangents)
    ii_xx, ii_yy, ii_xy = (proj_off(w, full_basis) for w in (f_xx, f_yy, f_xy))
    assert all(dot(w, t) == 0 for w in (ii_xx, ii_yy, ii_xy) for t in tangents)
    det_g = dot(hx, hx) * dot(hy, hy) - dot(hx, hy) ** 2
    return (dot(ii_xx, ii_yy) - dot(ii_xy, ii_xy)) / det_g, det_g


def commuting_formula(quads, x, y):
    qs = [(F(a), F(b)) for a, b, c in quads]
    assert all(F(a) == F(c) for a, _, c in quads)
    u2, v2 = (F(x) + F(y)) ** 2 / 2, (F(x) - F(y)) ** 2 / 2
    A = F(1) + sum(((a + b) ** 2 for a, b in qs), F(0)) / 2
    B = F(1) + sum(((a - b) ** 2 for a, b in qs), F(0)) / 2
    C = F(1) + sum(((a + b) * (a - b) for a, b in qs), F(0)) / 2
    D = (F(1) + A * u2) * (F(1) + B * v2) - C * C * u2 * v2
    return C / (D * D), D


class GlobalFisherTest(unittest.TestCase):
    def test_commuting_closed_form(self):
        families = (
            [],
            [(1, 0, 1)],
            [(0, 1, 0), (0, 1, 0)],
            [(0, 2, 0)],
            [(2, 1, 2), (F(-1, 2), F(3, 4), F(-1, 2))],
            [(F(1, 3), F(-2, 3), F(1, 3)), (F(-2, 5), F(4, 5), F(-2, 5))],
        )
        pts = ((0, 0), (1, 0), (1, 1), (1, -1), (F(2, 3), F(-1, 5)), (-2, 3))
        signs = set()
        for quads in families:
            for x, y in pts:
                k, d = global_fisher_k(quads, x, y)
                k_exp, d_exp = commuting_formula(quads, x, y)
                self.assertEqual((k, d), (k_exp, d_exp))
                signs.add((k > 0) - (k < 0))
        self.assertEqual(signs, {-1, 0, 1})
        q = [(2, 1, 2), (0, F(3, 2), 0)]
        self.assertEqual(global_fisher_k(q, F(3, 4), F(-1, 2), zs=(5, -7), h=F(2, 7)),
                         commuting_formula(q, F(3, 4), F(-1, 2)))

    def test_noncommuting_sign_flip(self):
        blocks = [(2, 0, 0), (0, 1, 0)]
        k0, d0 = global_fisher_k(blocks, 0, 0)
        k1, d1 = global_fisher_k(blocks, 1, 0)
        self.assertEqual((k0, d0), (F(1, 2), F(1)))
        self.assertGreater(k0, 0)
        self.assertEqual((k1, d1), (F(-1, 72), F(6)))
        self.assertLess(k1, 0)
        self.assertEqual(global_fisher_k(blocks, 1, 0, zs=(3, -4), h=F(3, 5)), (k1, d1))

    def test_trace_free_law(self):
        for coeffs in [[(0, F(1, 2))]*2, [(0,F(1, 2)), (F(1, 2),0)],
                       [(F(1, 3), F(1, 4)), (F(1, 5), F(-1, 6)), (0, F(2, 3))]]:
            blocks = [(a,b,-a) for a,b in coeffs]
            p = sum((a*a for a,b in coeffs), F(0))/2
            q = sum((b*b for a,b in coeffs), F(0))/2
            r = sum((a*b for a,b in coeffs), F(0))/2
            for x,y in [(0,0), (1,1), (4,2), (-3,4), (F(7,3), F(-11,5)), (20,0)]:
                k,d = global_fisher_k(blocks,x,y)
                self.assertEqual(k*d*d, 1-p-q-2*(p*q-r*r)*(x*x+y*y))

    def test_sharp_boundary(self):
        b = F(2,3)
        crossed = [(0,b,0), (b,0,-b)]
        aligned = [(0,b,0)]*2
        for x, sign in [(F(8,4), 1), (F(9,4), 0), (F(10,4), -1)]:
            y = F(3,4)
            k,_ = global_fisher_k(crossed,x,y)
            self.assertEqual((k > 0) - (k < 0), sign)
            self.assertGreater(global_fisher_k(aligned,x,y)[0], 0)
