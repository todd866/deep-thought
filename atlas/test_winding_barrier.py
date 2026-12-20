"""Quadratic wrapped-ring energy along the one-turn unwind path."""
from fractions import Fraction as Q
from itertools import product
import unittest


def edges(N, t):
    a = (Q(1) - t) / N
    return [a] * (N - 1) + [Q(1) - (N - 1) * a]


def inc(e):
    return e - round(e)


def energy(N, t):
    return sum(inc(e) ** 2 for e in edges(N, t))


class WindingBarrier(unittest.TestCase):
    def test_unwind_fractions(self):
        for N in range(3, 17):
            peak = Q(N, 4 * (N - 1))
            t_peak = Q(N - 2, 2 * (N - 1))
            self.assertEqual(energy(N, Q(0)), Q(1, N))
            self.assertEqual(energy(N, Q(1)), Q(0))
            self.assertEqual(energy(N, t_peak), peak)
            for k in range(2 * N - 1):
                t = Q(k, 2*(N-1))
                self.assertEqual(sum(edges(N, t)), 1)
                self.assertLessEqual(energy(N, t), peak)
            self.assertEqual(peak - Q(1, N), Q((N-2)**2, 4*N*(N-1)))

    def test_boundary_lower_bound(self):
        # Integer ticks with denominator 2m. By symmetry place the half-turn first.
        for m in range(2, 6):
            exact = set()
            for tail in product(range(-m, m+1), repeat=m):
                if (m + sum(tail)) % (2*m):
                    continue
                cost = m*m + sum(x*x for x in tail)
                if cost == m*(m+1):
                    exact.add(tail)
                if cost < m*(m+1):
                    self.fail(tail)
                # The excess bounds the centred sum of squares.
                if m*(cost - m*(m+1)) < m*(cost-m*m) - sum(tail)**2:
                    self.fail(tail)
            self.assertEqual(exact, {(-1,)*m, (1,)*m})
