"""Finite sharpness and mixed linear examples for simultaneous phase reversals."""
from fractions import Fraction as Q
from itertools import product, combinations
from unittest import TestCase


class PhaseKernel(TestCase):
    def test_coordinate_observer(self):
        for n in range(1, 6):
            for m in range(2*n+2):
                groups = {}
                for z in product((1, -1, 1j, -1j), repeat=n):
                    key = tuple(t for a in z for t in (a.real, a.imag))[:m]
                    groups.setdefault(key, []).append(z)
                best = max((sum(a == -b for a, b in zip(x, y))
                            for g in groups.values() for x, y in combinations(g, 2)), default=0)
                self.assertEqual(best, max(0, n-m//2))

    def test_mixed_readout(self):
        for k in range(1, 9):
            # k pairs, k complex readings, each combining both members of a pair.
            a, b = Q(3, 5), Q(4, 5)
            u = [(1, 0), (-a, b)]*k
            v = [(-1, 0), (a, b)]*k
            def observe(z):
                raw = [a*z[2*i][j] + z[2*i+1][j] for i in range(k) for j in range(2)]
                return [x + sum(raw) for x in raw]
            self.assertEqual(observe(u), observe(v))
            self.assertEqual(sum(x == (-y[0], -y[1]) for x, y in zip(u, v)), k)
