"""Exact Fraction checks for rigid optimal geometry and the defect identity."""
from fractions import Fraction as Q
import unittest


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def norm2(v):
    return dot(v, v)


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def scale(c, v):
    return [c * x for x in v]


def sign(i, word):
    return Q(1) if (word >> i) & 1 else Q(-1)


def givens_rotate(rows, i, j, c, s):
    ri, rj = rows[i], rows[j]
    rows[i] = [c * a - s * b for a, b in zip(ri, rj)]
    rows[j] = [s * a + c * b for a, b in zip(ri, rj)]


def rational_rotation(n):
    rows = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    c, s = Q(3, 5), Q(4, 5)
    for i in range(0, n, 2):
        givens_rotate(rows, i, i + 1, c, s)
    if n > 2:
        for i in range(1, n, 2):
            givens_rotate(rows, i, (i + 1) % n, c, s)
    return rows


def agg(u, word):
    d = len(u[0])
    return [sum((sign(i, word) * u[i][k] for i in range(len(u))), Q(0)) for k in range(d)]


def full_cost(u, v, h2):
    total_h = sum((sum(hx, Q(0)) for hx in h2), Q(0))
    return sum((norm2(ui) for ui in u), Q(0)) + sum((norm2(vx) for vx in v), Q(0)) + 2 * total_h


def defect_terms(u, v, h2, gamma, r):
    n = len(u)
    align = slack = mixed = Q(0)
    for x, (vx, hx) in enumerate(zip(v, h2)):
        ax = agg(u, x)
        sum_h = sum(hx, Q(0))
        a_x = norm2(sub(ax, scale(r, vx)))
        s_x = 2 * r * (sum((sign(i, x) * dot(u[i], vx) for i in range(n)), Q(0)) + sum_h - n * gamma)
        m_x = 2 * r * (r - 1) * sum_h
        align += a_x
        slack += s_x
        mixed += m_x
    return align, slack, mixed


class RigidGeometryTest(unittest.TestCase):
    def check_robust(self, u, v, h2, gamma, exact=False):
        for x, (vx, hx) in enumerate(zip(v, h2)):
            for i, (ui, hij) in enumerate(zip(u, hx)):
                self.assertGreaterEqual(hij, 0)
                k = dot(ui, vx) - hij
                if (x >> i) & 1:
                    self.assertEqual(k, gamma) if exact else self.assertGreaterEqual(k, gamma)
                else:
                    self.assertEqual(k, -gamma) if exact else self.assertLessEqual(k, -gamma)

    def build_ideal(self, n):
        N = 1 << n
        r = Q(1 << (n // 2))
        self.assertEqual(r * r, N)
        gamma = r
        basis = rational_rotation(n)
        for i in range(n):
            self.assertGreaterEqual(sum(1 for x in basis[i] if x != 0), 2)
            for j in range(n):
                self.assertEqual(dot(basis[i], basis[j]), Q(1 if i == j else 0))
        u = [scale(r, qi) for qi in basis]
        v = [scale(Q(1, r), agg(u, x)) for x in range(N)]
        h2 = [[Q(0)] * n for _ in range(N)]
        return N, r, gamma, u, v, h2

    def test_ideal_rotated_geometry_and_optimal_cost(self):
        for n in (2, 4, 6):
            N, r, gamma, u, v, h2 = self.build_ideal(n)
            self.check_robust(u, v, h2, gamma, exact=True)
            for i in range(n):
                for j in range(n):
                    self.assertEqual(dot(u[i], u[j]), gamma * r if i == j else Q(0))
            step = 4 * gamma / r
            for x in range(N):
                for y in range(x, N):
                    self.assertEqual(norm2(sub(v[x], v[y])), step * (x ^ y).bit_count())
            opt = 2 * gamma * n * r
            cost = full_cost(u, v, h2)
            self.assertEqual(cost, opt)
            self.assertEqual(defect_terms(u, v, h2, gamma, r), (Q(0), Q(0), Q(0)))

    def test_scaling_saturates_error_bound(self):
        for n in (2, 4, 6):
            _, r, gamma, u0, v0, h2 = self.build_ideal(n)
            u = [scale(Q(3), ui) for ui in u0]
            v = [scale(Q(1, 3), vx) for vx in v0]
            self.check_robust(u, v, h2, gamma, exact=True)
            excess = full_cost(u, v, h2) - 2 * gamma * n * r
            self.assertGreater(excess, 0)
            self.assertEqual(defect_terms(u, v, h2, gamma, r), (r*r*excess, 0, 0))

    def test_nonideal_robust_defect_identity(self):
        for n in (2, 4, 6):
            N, r, gamma, u0, v0, _ = self.build_ideal(n)
            u = [scale(Q(2), ui) for ui in u0]
            v = [scale(Q(1, 2), vx) for vx in v0]
            h2 = [
                [Q(1) if (not ((x >> i) & 1) and (x + i) % 2 == 0) else Q(0) for i in range(n)]
                for x in range(N)
            ]
            total_h = sum((sum(hx, Q(0)) for hx in h2), Q(0))
            self.assertGreater(total_h, 0)
            self.assertLess(total_h, n * (N // 2))
            self.check_robust(u, v, h2, gamma, exact=False)
            cost = full_cost(u, v, h2)
            opt = 2 * gamma * n * r
            self.assertGreater(cost, opt)
            align, slack, mixed = defect_terms(u, v, h2, gamma, r)
            self.assertGreater(align, 0)
            self.assertGreater(slack, 0)
            self.assertGreater(mixed, 0)
            self.assertEqual(r * r * (cost - opt), align + slack + mixed)


if __name__ == "__main__":
    unittest.main()
