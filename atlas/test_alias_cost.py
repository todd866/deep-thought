"""Exact checks for aliased context partitions, erased zeros, and Hessian cost."""
from functools import reduce
from operator import or_
import unittest


def class_rep(cls):
    return reduce(or_, cls, 0)


def erased_zeros(part):
    return sum((class_rep(c) ^ w).bit_count() for c in part for w in c)


def all_partitions(items):
    if not items:
        yield []
        return
    head, tail = items[0], items[1:]
    for part in all_partitions(tail):
        yield [[head]] + part
        for i in range(len(part)):
            yield part[:i] + [[head] + part[i]] + part[i + 1:]


class AliasCostTest(unittest.TestCase):
    def check_construction(self, n, part):
        N, r = 1 << n, 1 << (n // 2)
        self.assertEqual(r * r, N)
        self.assertTrue(all(part))
        self.assertEqual(sorted(w for c in part for w in c), list(range(N)))
        gamma = r
        rep_of = {w: class_rep(c) for c in part for w in c}
        u = [[r if j == i else 0 for j in range(n)] for i in range(n)]
        v = [[1 if (rep_of[x] >> j) & 1 else -1 for j in range(n)] for x in range(N)]
        for c in part:
            self.assertEqual(len({tuple(v[w]) for w in c}), 1)
        h2 = [[2 * gamma if ((rep_of[x] ^ x) >> i) & 1 else 0 for i in range(n)] for x in range(N)]
        for x in range(N):
            self.assertEqual(x & rep_of[x], x)
            for i in range(n):
                k = sum(a * b for a, b in zip(u[i], v[x])) - h2[x][i]
                self.assertEqual(k, gamma if (x >> i) & 1 else -gamma)
        D = erased_zeros(part)
        F = sum(a * a for ui in u for a in ui) + sum(a * a for vx in v for a in vx) + 2 * sum(sum(hx) for hx in h2)
        self.assertEqual(F, 2 * gamma * n * r + 4 * gamma * D)
        return D

    def test_exhaustive_partitions_n_le_3(self):
        for n, bell in ((0, 1), (1, 2), (2, 15), (3, 4140)):
            N, count = 1 << n, 0
            for part in all_partitions(list(range(N))):
                count += 1
                self.assertGreaterEqual(erased_zeros(part), N - len(part))
                for c in part:
                    rep = class_rep(c)
                    rep_cost = sum((rep ^ w).bit_count() for w in c)
                    self.assertTrue(all((w & rep) == w for w in c))
                    for b in range(N):
                        if all((w & b) == w for w in c):
                            cost = sum((b ^ w).bit_count() for w in c)
                            self.assertTrue(cost == rep_cost if b == rep else cost > rep_cost)
            self.assertEqual(count, bell)

    def test_merge_all_zero_and_all_one_costs_n(self):
        for n in (1, 2, 3, 4, 6):
            N = 1 << n
            part = [[0, N - 1]] + [[w] for w in range(1, N - 1)]
            self.assertEqual((len(part), erased_zeros(part)), (N - 1, n))

    def test_construction_n_2_4_6(self):
        for part in all_partitions(list(range(4))):
            self.check_construction(2, part)
        for n in (2, 4, 6):
            N = 1 << n
            cases = [
                [[w] for w in range(N)],
                [[0, N - 1]] + [[w] for w in range(1, N - 1)],
                [list(range(N))],
                [[2 * k, 2 * k + 1] for k in range(N // 2)],
                [[w for w in range(N) if w % 3 == m] for m in range(3)],
            ]
            for part in cases:
                self.check_construction(n, part)


if __name__ == "__main__":
    unittest.main()
