"""Exact checks for square-pulse Hankel identity, perturbation, and clock model."""
from fractions import Fraction as Q
from math import isqrt
import unittest


def s(t):
    return int(t > 0 and isqrt(t) ** 2 == t)


def hankel(seq, k, size=None):
    n = 2 * k - 1 if size is None else size
    return [[seq(k * k + i - j) for j in range(n)] for i in range(n)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def rank(matrix):
    rows = [[Q(x) for x in row] for row in matrix]
    r, n = 0, len(rows[0])
    for col in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if piv is not None:
            rows[r], rows[piv] = rows[piv], rows[r]
            pv = rows[r][col]
            for i in range(r + 1, len(rows)):
                f = rows[i][col] / pv
                rows[i][col:] = [rows[i][j] - f * rows[r][j] for j in range(col, n)]
            r += 1
    return r


class ScalarReturnTest(unittest.TestCase):
    def test_shifted_hankel_identity_and_boundaries(self):
        self.assertTrue(all(s(t) == 0 for t in (-9, -4, -1, 0, 2, 3, 5, 8)))
        for k in range(1, 13):
            self.assertEqual(hankel(s, k), eye(2 * k - 1))
            self.assertEqual((s((k + 1) ** 2 - 1), s((k + 1) ** 2)), (0, 1))
            if k >= 2:
                ext = hankel(s, k, 2 * k)
                self.assertEqual((ext[0][2 * k - 2], ext[0][2 * k - 1]), (0, 1))
                self.assertNotEqual(ext, eye(2 * k))
        self.assertEqual(hankel(s, 1, 2), eye(2))

    def test_rank_losing_identity_perturbation(self):
        for n in (1, 2, 3, 5, 7, 9, 15):
            p = [[Q(i == j) - Q(1, n) for j in range(n)] for i in range(n)]
            diffs = [abs(Q(i == j) - p[i][j]) for i in range(n) for j in range(n)]
            self.assertEqual(set(diffs), {Q(1, n)})
            self.assertEqual([sum(row) for row in p], [Q(0)] * n)
            self.assertEqual((rank(eye(n)), rank(p)), (n, n - 1))

    def test_nonequilibrium_clock_counterexample(self):
        step = lambda st: (st[0] + 1, st[1])
        read = lambda st: s(st[0]) * st[1]
        for amp in (1, 3):
            st, seen, obs = (0, amp), set(), []
            for t in range(100):
                self.assertEqual((len(st), st[1], st in seen), (2, amp, False))
                seen.add(st)
                obs.append(read(st))
                self.assertEqual(obs[-1], s(t) * amp)
                st = step(st)
            if amp == 1:
                for k in range(1, 10):
                    m = hankel(obs.__getitem__, k)
                    self.assertEqual((m, rank(m)), (eye(2 * k - 1), 2 * k - 1))
