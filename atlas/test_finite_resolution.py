"""Exact checks for finite-resolution context aliasing and Hessian cost."""
from fractions import Fraction
import unittest

from atlas.test_alias_cost import all_partitions, class_rep, erased_zeros


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def sample_deltas(gamma):
    return [gamma * Fraction(p, q) for p, q in ((0, 1), (1, 3), (1, 2), (1, 1), (3, 2), (5, 3), (2, 1))]


class FiniteResolutionTest(unittest.TestCase):
    def check_construction(self, n, part, delta):
        N, r = 1 << n, Fraction(1 << (n // 2))
        gamma = r
        self.assertEqual(r * r, N)
        self.assertTrue(all(part) and sorted(w for c in part for w in c) == list(range(N)))
        self.assertTrue(0 <= delta <= 2 * gamma)
        rep_of = {w: class_rep(c) for c in part for w in c}
        u = [[r if j == i else Fraction(0) for j in range(n)] for i in range(n)]
        v = [
            [Fraction(1) if (x >> i) & 1 else (gamma - delta) / r if (rep_of[x] >> i) & 1 else Fraction(-1) for i in range(n)]
            for x in range(N)
        ]
        h2 = [[2 * gamma - delta if ((rep_of[x] ^ x) >> i) & 1 else Fraction(0) for i in range(n)] for x in range(N)]
        for x in range(N):
            for i in range(n):
                self.assertGreaterEqual(h2[x][i], 0)
                self.assertEqual(dot(u[i], v[x]) - h2[x][i], gamma if (x >> i) & 1 else -gamma)
        for c in part:
            for x in c:
                for y in c:
                    diff = [a - b for a, b in zip(v[x], v[y])]
                    for i in range(n):
                        gap = abs(dot(u[i], diff))
                        self.assertLessEqual(gap, delta)
                        self.assertEqual(gap, delta if ((x ^ y) >> i) & 1 else 0)
        D = erased_zeros(part)
        H = sum((h2[x][i] for x in range(N) for i in range(n)), Fraction(0))
        self.assertEqual(H, (2 * gamma - delta) * D)
        full = sum((dot(ui, ui) for ui in u), Fraction(0)) + sum((dot(vx, vx) for vx in v), Fraction(0)) + 2 * H
        self.assertEqual(full, 2 * gamma * n * r + (2 * gamma - delta) * (2 - delta / (gamma * r)) * D)
        self.assertGreaterEqual(full, 2 * gamma * n * r + 2 * (1 - 1 / r) * H)
        return D, H, full

    def test_exhaustive_n2(self):
        deltas, count = sample_deltas(Fraction(2)), 0
        for part in all_partitions(list(range(4))):
            count += 1
            for delta in deltas:
                self.check_construction(2, part, delta)
        self.assertEqual(count, 15)

    def test_samples_n4(self):
        n, N, gamma = 4, 16, Fraction(4)
        cases = [
            [[w] for w in range(N)],
            [[0, N - 1]] + [[w] for w in range(1, N - 1)],
            [list(range(N))],
            [[2 * k, 2 * k + 1] for k in range(N // 2)],
            [[w for w in range(N) if w % 3 == m] for m in range(3)],
            [[w for w in range(N) if w.bit_count() == k] for k in range(n + 1)],
            [[w, (N - 1) ^ w] for w in range(N // 2)],
        ]
        for part in cases:
            for delta in sample_deltas(gamma):
                D, H, full = self.check_construction(n, part, delta)
                if delta == 0:
                    self.assertEqual(full, 2 * gamma * n * gamma + 4 * gamma * D)
                if delta == 2 * gamma:
                    self.assertEqual((H, full), (0, 2 * gamma * n * gamma))


if __name__ == "__main__":
    unittest.main()
