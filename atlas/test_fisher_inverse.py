"""Independent exact Fraction checks for Fisher inverse recovery and two-reading ambiguity."""
from fractions import Fraction
import unittest

F = Fraction


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def saddle_q(x, y, a, b):
    return a * (x * x - y * y) / 2 + b * x * y


def graph_coords(x, y, coeffs):
    base = (x, y, (x * x + y * y) / 2)
    qs = tuple(saddle_q(x, y, a, b) for a, b in coeffs)
    return base, qs


def directional_metric(coeffs, x, y, dx, dy, h=F(1, 2)):
    """Norm squared of directional derivative of (x, y, (x^2+y^2)/2, q_i/sqrt(2))."""
    cs = tuple((F(a), F(b)) for a, b in coeffs)
    x, y, dx, dy, h = F(x), F(y), F(dx), F(dy), F(h)
    b_p, q_p = graph_coords(x + h * dx, y + h * dy, cs)
    b_m, q_m = graph_coords(x - h * dx, y - h * dy, cs)
    db = tuple((p - m) / (2 * h) for p, m in zip(b_p, b_m))
    dq = tuple((p - m) / (2 * h) for p, m in zip(q_p, q_m))
    return dot(db, db) + dot(dq, dq) / 2


def base_metric(x, y, dx, dy):
    x, y, dx, dy = F(x), F(y), F(dx), F(dy)
    return dx * dx + dy * dy + (x * dx + y * dy) ** 2


def metric_reading(coeffs, x, y, dx, dy, h=F(1, 2)):
    r2 = F(x) ** 2 + F(y) ** 2
    return (directional_metric(coeffs, x, y, dx, dy, h) - base_metric(x, y, dx, dy)) / (r2 * r2)


def saddle_gram(coeffs):
    cs = tuple((F(a), F(b)) for a, b in coeffs)
    p = sum((a * a for a, _ in cs), F(0)) / 2
    q = sum((b * b for _, b in cs), F(0)) / 2
    r = sum((a * b for a, b in cs), F(0)) / 2
    return p, q, r


def coeff_tangent(x, y, u):
    x, y, u1, u2 = F(x), F(y), F(u[0]), F(u[1])
    return (u1 * x + u2 * y, -u1 * y + u2 * x)


def quad_form(mat, u):
    u1, u2 = F(u[0]), F(u[1])
    return (
        u1 * (mat[0][0] * u1 + mat[0][1] * u2)
        + u2 * (mat[1][0] * u1 + mat[1][1] * u2)
    )


def rank_one_match(u, v):
    u = (F(u[0]), F(u[1]))
    v = (F(v[0]), F(v[1]))
    if dot(u, v) < 0:
        v = (-v[0], -v[1])
    c = dot(u, v)
    w = (u[0] + v[0], u[1] + v[1])
    denom = 4 * (1 + c) ** 2
    mat = (
        (w[0] * w[0] / denom, w[0] * w[1] / denom),
        (w[1] * w[0] / denom, w[1] * w[1] / denom),
    )
    return mat, c, w


class FisherInverseTest(unittest.TestCase):
    def test_three_readings_recover_gram(self):
        families = (
            [],
            [(1, 0)],
            [(0, F(2, 3))],
            [(F(1, 2), F(-3, 4))],
            [(F(1, 3), F(1, 4)), (F(1, 5), F(-1, 6)), (0, F(2, 3))],
            [(F(-2, 5), F(7, 3)), (F(3, 7), F(1, 2)), (F(-1, 2), F(-5, 6))],
        )
        pts = (
            (1, 0),
            (0, -3),
            (1, 1),
            (2, -2),
            (F(3, 5), F(-7, 4)),
            (-4, 9),
            (F(-11, 7), F(2, 13)),
        )
        for coeffs in families:
            p, q, r = saddle_gram(coeffs)
            for x, y in pts:
                e = (F(x), F(-y))
                f = (F(y), F(x))
                ef = (e[0] + f[0], e[1] + f[1])
                self.assertEqual(directional_metric([], x, y, *e), base_metric(x, y, *e))
                me = metric_reading(coeffs, x, y, *e)
                mf = metric_reading(coeffs, x, y, *f)
                mef = metric_reading(coeffs, x, y, *ef)
                self.assertEqual(me, p)
                self.assertEqual(mf, q)
                self.assertEqual(mef, p + q + 2 * r)
                self.assertEqual((me, mf, (mef - me - mf) / 2), (p, q, r))
        self.assertEqual(
            metric_reading(families[-1], F(3, 5), F(-7, 4), F(3, 5), F(7, 4), h=F(3, 7)),
            saddle_gram(families[-1])[0],
        )

    def test_two_unit_directions_rank_one_matches_quarter_identity(self):
        unit_dirs = (
            (F(1), F(0)),
            (F(0), F(1)),
            (F(-1), F(0)),
            (F(3, 5), F(4, 5)),
            (F(-5, 13), F(12, 13)),
            (F(8, 17), F(-15, 17)),
            (F(-7, 25), F(-24, 25)),
            (F(20, 29), F(21, 29)),
        )
        quarter_i = ((F(1, 4), F(0)), (F(0), F(1, 4)))
        iso_coeffs = [(F(1, 2), F(0)), (F(1, 2), F(0)), (F(0), F(1, 2)), (F(0), F(1, 2))]
        self.assertEqual(saddle_gram(iso_coeffs), (F(1, 4), F(1, 4), F(0)))
        pts = ((1, 0), (F(3, 5), F(-7, 4)), (-2, 5))

        saw_flip = False
        for u in unit_dirs:
            self.assertEqual(dot(u, u), F(1))
            for v0 in unit_dirs:
                self.assertEqual(dot(v0, v0), F(1))
                if dot(u, v0) < 0:
                    saw_flip = True
                mat, c, w = rank_one_match(u, v0)
                self.assertGreaterEqual(c, F(0))
                self.assertEqual(mat[0][1], mat[1][0])
                # Matches I/4 on both coefficient readings.
                self.assertEqual(quad_form(mat, u), quad_form(quarter_i, u))
                self.assertEqual(quad_form(mat, v0), quad_form(quarter_i, v0))
                self.assertEqual(quad_form(mat, u), F(1, 4))
                self.assertEqual(quad_form(mat, v0), F(1, 4))
                # Rank one (nonzero with zero determinant) and trace < 1.
                det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
                trace = mat[0][0] + mat[1][1]
                self.assertEqual(det, F(0))
                self.assertGreater(trace, F(0))
                self.assertLess(trace, F(1))
                self.assertEqual(trace, F(1, 2) / (1 + c))

                # Realize M directly as a rational saddle pair and compare raw directional metrics.
                scale = 2 * (1 + c)
                rank1_coeffs = [(w[0] / scale, w[1] / scale)] * 2
                self.assertEqual(saddle_gram(rank1_coeffs), (mat[0][0], mat[1][1], mat[0][1]))
                for x, y in pts:
                    for d in (coeff_tangent(x, y, u), coeff_tangent(x, y, v0)):
                        self.assertEqual(
                            directional_metric(rank1_coeffs, x, y, *d),
                            directional_metric(iso_coeffs, x, y, *d),
                        )
                        self.assertEqual(metric_reading(rank1_coeffs, x, y, *d), F(1, 4))

        self.assertTrue(saw_flip)


if __name__ == "__main__":
    unittest.main()
