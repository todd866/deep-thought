"""Unit tests for the discrete nonnegative geometric angle-budget envelope."""
import math, random, unittest

def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)

def envelope(p, r, x, ys, es):
    assert len(p) == len(r) == len(ys) == len(es) > 0 and abs(sum(p) - 1.0) < 1e-12
    assert all(w > 0.0 and rad > 0.0 for w, rad in zip(p, r)) and abs(dot(x, x) - 1.0) < 1e-12
    signed = mean_h = mean_h2 = max_sin = 0.0
    for w, rad, y, e in zip(p, r, ys, es):
        assert abs(dot(y, y) - 1.0) < 1e-12 and abs(dot(e, e) - 1.0) < 1e-12
        inv_sr = 1.0 / math.sqrt(rad)
        xy = cross(x, y)
        s = dot(x, e) * dot(e, xy) * inv_sr
        h = abs(s)
        signed, mean_h, mean_h2 = signed + w * s, mean_h + w * h, mean_h2 + w * h * h
        max_sin = max(max_sin, math.sqrt(dot(xy, xy)) * inv_sr)
    return abs(signed), mean_h, math.sqrt(mean_h2), max_sin

class TestAngleBudget(unittest.TestCase):
    def assert_chain(self, vals, eps=1e-12):
        a, b, c, d = vals
        self.assertTrue(0.0 <= a <= b + eps and b <= c + eps and c <= d/2 + eps)

    def test_deterministic_random_unit_vectors(self):
        rng = random.Random(20261217)
        u = lambda: unit((rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)))
        for _ in range(40):
            n = 16
            raw = [rng.uniform(0.1, 2.0) for _ in range(n)]
            p = [w / sum(raw) for w in raw]
            r = [rng.uniform(0.05, 5.0) for _ in range(n)]
            self.assert_chain(envelope(p, r, u(), [u() for _ in range(n)], [u() for _ in range(n)]))

    def test_antiparallel(self):
        x = (1.0, 0.0, 0.0)
        vals = envelope([0.4, 0.6], [0.25, 4.0], x, [(-1, 0, 0)] * 2, [unit((1, 1, 1)), unit((1, -2, 1))])
        self.assert_chain(vals)
        self.assertTrue(all(abs(v) < 1e-12 for v in vals))

    def test_strongly_misaligned_zero_coupling(self):
        x = (1.0, 0.0, 0.0)
        a, b, c, d = envelope([0.5, 0.5], [1.0, 0.25], x, [(0, 1, 0), (0, 0, 1)], [(0, 0, 1), x])
        self.assert_chain((a, b, c, d))
        self.assertTrue(max(a, b, c) < 1e-12 and abs(d - 2.0) < 1e-12)

    def test_vanishing_mass_outlier(self):
        eps, x = 1e-8, (1.0, 0.0, 0.0)
        a, b, c, d = envelope([eps, 1.0 - eps], [1e-4, 1.0], x, [(0, 1, 0), x], [unit((1, 0, 1)), x])
        self.assert_chain((a, b, c, d))
        self.assertAlmostEqual(b, 5e-7, places=12)
        self.assertAlmostEqual(c, 5e-3, places=12)
        self.assertAlmostEqual(d, 100.0, places=12)

    def test_equal_angles_opposite_effects(self):
        x, y = (1, 0, 0), (0, 1, 0)
        a, b = unit((1, 0, 1)), unit((1, 0, -1))
        for es, expected in [([x, x], (0, 0)), ([a, a], (0.5, 0.5)),
                             ([a, b], (0, 0.5))]:
            vals = envelope([0.5, 0.5], [1, 1], x, [y, y], es)
            self.assert_chain(vals)
            for got, want in zip(vals, expected):
                self.assertAlmostEqual(got, want)

    def test_scale_law(self):
        x = (1.0, 0.0, 0.0)
        ys = [(0, 1, 0), (0, 1, 0), unit((1, 1, 0))]
        es = [unit((1, 0, 1)), unit((1, 0, -1)), unit((2, 0, 1))]
        p, r = [0.5, 0.3, 0.2], [1.0, 0.5, 2.0]
        base = envelope(p, r, x, ys, es)
        self.assertTrue(base[0] < base[1] < base[2] < base[3])
        for scale in (0.25, 4.0, 9.0):
            scaled = envelope(p, [rad * scale for rad in r], x, ys, es)
            self.assert_chain(scaled)
            self.assertTrue(all(abs(sv - bv / math.sqrt(scale)) < 1e-12 for bv, sv in zip(base, scaled)))

if __name__ == "__main__":
    unittest.main()
