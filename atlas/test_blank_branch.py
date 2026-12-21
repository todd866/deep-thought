"""Blank public display until depth two; full walks vs radial bounds."""
from unittest import TestCase

from atlas.test_branch_store import edges, radial, walk


def m_level(b, depth, n):
    values = [0.0] + [1.0] * depth
    for _ in range(n):
        values = radial(b, values)
    return values[1]


def public_signed(prob):
    return sum(v[0] * p for v, p in prob.items() if len(v) >= 2)


class BlankBranch(TestCase):
    def assert_in_radial(self, b, depth, n, signal):
        lo = b / (b + 1) * m_level(b, depth, n - 1)
        hi = m_level(b, depth, n)
        self.assertGreaterEqual(signal + 1e-12, lo)
        self.assertLessEqual(signal, hi + 1e-12)

    def test_depth1_no_write(self):
        for b in (2, 3):
            for start in ((1,), (-1,)):
                graph = edges(b, 1)
                prob = {v: float(v == start) for v in graph}
                p = 1 / (b + 1)
                for _ in range(40):
                    prob = walk(graph, prob, p)
                    self.assertEqual(public_signed(prob), 0.0)

    def test_full_walk_bounds(self):
        for b in (2, 3):
            for depth in (2, 3, 4):
                graph = edges(b, depth)
                p = 1 / (b + 1)
                for start in ((1,), (-1,)):
                    prob = {v: float(v == start) for v in graph}
                    sign = start[0]
                    for n in range(1, 81):
                        prob = walk(graph, prob, p)
                        self.assert_in_radial(b, depth, n, sign * public_signed(prob))

    def test_coherent_input(self):
        from cmath import exp
        from itertools import product
        from math import cos, pi, sqrt

        # Level-one vectors in swap coordinates are the Bell +/- pair.
        graph = edges(2, 3)
        swaps = [{v: v for v in graph} for _ in range(3)]
        for v, neighbours in graph.items():
            unused = (s for s in swaps if s[v] == v)
            for u in neighbours:
                if len(u) > len(v):
                    s = next(unused)
                    s[v], s[u] = u, v

        def basis(amp):
            out = amp.copy()
            a, b = amp[(1,)], amp[(-1,)]
            out[(1,)], out[(-1,)] = (a+b)/sqrt(2), (a-b)/sqrt(2)
            return out

        def update(amp, c):
            tmp = basis(amp)
            return basis({v: tmp[swaps[c][v]] for v in graph})

        for phi in (0., .71, pi/2, pi):
            initial = dict.fromkeys(graph, 0j)
            initial[(1,)] = 1/sqrt(2)
            initial[(-1,)] = exp(1j*phi)/sqrt(2)
            radial_signal = [0., 0., 1., 1.]
            for n in range(6):
                total = 0.
                for history in product(range(3), repeat=n):
                    amp = initial
                    for c in history:
                        amp = update(amp, c)
                    total += public_signed({v: abs(a)**2 for v, a in amp.items()})
                    for c in reversed(history):
                        amp = update(amp, c)
                    for v in graph:
                        self.assertAlmostEqual(amp[v], initial[v])
                self.assertAlmostEqual(total/3**n, cos(phi)*radial_signal[1])
                radial_signal = radial(2, radial_signal)
