"""Finite checks using integer ticks of length 2π/5."""
import math
import random
import unittest


def pair(k, m):
    return m*m + k if k < m else k*k + k + m


def idx(n):
    r = math.isqrt(n)
    return min(r, n - r*r)


def echo(n):
    return 5**(n+1) + 5**idx(n)


def read(c, ticks):
    # Reduce the phase before float conversion, even at enormous ticks.
    return math.fsum(x * 5.0**(-j) * math.sin(
        math.tau * ((ticks % (5**(j+1))) / (5**(j+1))))
        for j, x in enumerate(c))


class EchoTest(unittest.TestCase):
    def test_returns(self):
        rng = random.Random(22)
        c = [rng.uniform(-1, 1) for _ in range(100)]
        for n in range(100):
            self.assertGreaterEqual(echo(n+1) - echo(n), 3 * 5**(n+1))
            # Cancel the identical prefix before measuring the small discrepancy.
            tail = [0] * (n+1) + c[n+1:]
            self.assertLessEqual(abs(read(tail, echo(n)) - read(tail, 5**idx(n))),
                                 2.5 * 5.0**(-n-1))
            self.assertAlmostEqual(read(c, echo(n)) - read(c, 5**idx(n)),
                                   read(tail, echo(n)) - read(tail, 5**idx(n)), places=14)

    def test_single_mode_reappears(self):
        for k in (0, 2, 8):
            c = [0]*k + [1]
            self.assertEqual(read(c, 5**(k+1)), 0)
            target = read(c, 5**k)
            self.assertGreater(target, 0)
            for m in range(30):
                n = pair(k, m)
                self.assertEqual(idx(n), k)
                self.assertEqual(read(c, echo(n)), target)

    def test_sparse_budget(self):
        for n in range(20):
            for tail in ([1]*40, [(-1)**j for j in range(40)]):
                c = [0]*n + tail
                cost = math.fsum(read(c, 5**k)**2 for k in range(len(c)))
                self.assertLess(cost, 125/64 * 5.0**(-n))
