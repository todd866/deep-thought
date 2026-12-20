from fractions import Fraction as Q
from unittest import TestCase

def inc(y):
    return y - round(y)

def props(c):
    P = sum(c)
    return P, [x / P for x in c]

def energy(c, y):
    return sum(inc(yi) ** 2 / ci for yi, ci in zip(y, c))

def straight(c, j, t):
    p = props(c)[1]
    return [(1 - t) * pi if i != j else (1 - t) * p[j] + t for i, pi in enumerate(p)]

def saddle(c, j):
    p = props(c)[1]
    d = 2 * (1 - p[j])
    return [pi / d if i != j else Q(1, 2) for i, pi in enumerate(p)]

def route(c, j, k, n):
    m, e = saddle(c, j), [Q(0)] * len(c)
    e[j] = 1
    s, u = [Q(1, len(c))] * len(c), Q(k, n)
    t, a, b = (2 * u, s, m) if u <= Q(1, 2) else (2 * u - 1, m, e)
    return [(1 - t) * x + t * y for x, y in zip(a, b)]

class WeakLink(TestCase):
    def test_straight_peak(self):
        for c in ([1, 2, 3], [2, 3, 5, 7], [4, 1, 1], [1] * 5):
            c = [Q(x) for x in c]
            P, ps = props(c)
            for j, pj in enumerate(ps):
                if pj > Q(1, 2):
                    continue
                peak = Q(1) / (4 * P * pj * (1 - pj))
                t0 = (Q(1, 2) - pj) / (1 - pj) if pj < Q(1, 2) else Q(0)
                self.assertEqual(energy(c, straight(c, j, t0)), peak)
                for k in range(41):
                    self.assertLessEqual(energy(c, straight(c, j, Q(k, 40))), peak)

    def test_scale_threshold(self):
        c = [Q(1), Q(2), Q(3)]
        P, ps = props(c)
        base = Q(1) / (4 * P * ps[1] * (1 - ps[1]))
        for k in (2, 5):
            ck = [k * x for x in c]
            self.assertEqual(Q(1) / (4 * sum(ck) * ps[1] * (1 - ps[1])), base / k)
        c2, ps2 = [Q(1), Q(1)], props([Q(1), Q(1)])[1]
        self.assertEqual((ps2[0], energy(c2, ps2)), (Q(1, 2), energy(c2, saddle(c2, 0))))

    def test_saddle_path(self):
        for c in ((3, 1), (5, 2, 1), (7, 3, 2), (4, 1, 2), (1, 2, 3)):
            c = [Q(x) for x in c]
            j = c.index(max(c))
            self.assertGreaterEqual(props(c)[1][j], Q(1, 2))
            u = [Q(1, len(c))] * len(c)
            e0 = energy(c, u)
            for k in range(81):
                self.assertLessEqual(energy(c, route(c, j, k, 80)), e0)
    def test_single_defect(self):
        for m in (2, 9, 99):
            for strength in (Q(1), Q(2, m), Q(1, m), Q(1, 2*m)):
                c = [1/strength] + [Q(1)]*m
                total, p = props(c)
                self.assertEqual(p[0] < Q(1, 2), strength > Q(1, m))
                peak = strength/4 + Q(1, 4*m)
                self.assertEqual(energy(c, saddle(c, 0)), peak)
                if p[0] < Q(1, 2):
                    self.assertEqual(energy(c, p), 1/total)
                    self.assertEqual(peak - energy(c, p),
                                     (m*strength-1)**2 / (4*m*(1+m*strength)))
