"""All two-state permutations compared with the report criterion."""
import math
from itertools import product, permutations
import unittest

CUE = (1, 0, 0, 0, 1)
PERMS = tuple(permutations(range(2)))


def works_forever(report):
    # Any nonconstant Boolean decoder is a relabeling of identity.
    # Try both starting states and all reversible operations.
    for start in range(2):
        for w in product(PERMS, repeat=2):
            for finish in product(PERMS, repeat=max(report)+1):
                seen = set()
                pending = {start}
                while pending:
                    s = pending.pop()
                    seen.add(s)
                    if any(w[p][s] != p for p in CUE):
                        break
                    pending.update(finish[y][w[p][s]] for p, y in zip(CUE, report))
                    pending -= seen
                else:
                    return True
    return False


class CueReturn(unittest.TestCase):
    def test_all_binary_reports(self):
        for report in product(range(2), repeat=5):
            self.assertEqual(works_forever(report), report in (CUE, tuple(1-p for p in CUE)))

    def test_ordered(self):
        for k in range(6):
            report = tuple(int(i < k) for i in range(5))
            self.assertFalse(works_forever(report))
        self.assertTrue(works_forever((0, 1, 1, 1, 2)))

    def test_repeatable_timing_cost(self):
        from fractions import Fraction as F
        def rate(group):
            return sum(F(z-a, z+a) for a, z in zip((0,)+group, group))
        xs = (1, 10, 20, 40, 400)
        costs = []
        for k in range(6):
            report = tuple(int(i < k) for i in range(5))
            for a, b in product((0, 1), repeat=2):
                code = [(a, b)[y] for y in report]
                costs.append(max(rate(tuple(x for x, v in zip(xs, code) if v == j))
                                 for j in (0, 1)))
        self.assertEqual(min(costs), F(71, 33))

class TestReversibleController(unittest.TestCase):
    def horizon(self, u0, u1):
        m, r, d = len(u0), {0}, 0
        while True:
            a, b = {u0[s] for s in r}, {u1[s] for s in r}
            ov, lb = a & b, 2 * len(r) - m
            self.assertGreaterEqual(len(ov), max(0, lb))
            if ov:
                return d, len(r), len(ov), lb
            r, d = a | b, d + 1
            self.assertEqual(len(r), 1 << d)

    def test_exhaustive_states_1_to_5(self):
        for m in range(1, 6):
            perms, bound = list(permutations(range(m))), math.floor(math.log2(m))
            hs = [self.horizon(u0, u1) for u0, u1 in product(perms, repeat=2)]
            self.assertEqual(max(h for h, *_ in hs), bound)
            self.assertTrue(all(lb > 0 for h, _, _, lb in hs if h == bound))

    def test_rotate_xor_register_1_to_7(self):
        for n in range(1, 8):
            m, mask = 1 << n, (1 << n) - 1
            u0 = tuple(((s << 1) & mask) | (s >> (n - 1)) for s in range(m))
            u1 = tuple(x ^ 1 for x in u0)
            self.assertEqual((set(u0), set(u1)), (set(range(m)), set(range(m))))
            self.assertEqual(self.horizon(u0, u1), (n, m, m, m))
            for bits in product((0, 1), repeat=n):
                s = 0
                for b in bits:
                    s = (u0, u1)[b][s]
                    self.assertEqual(s & 1, b)
                self.assertEqual(tuple((s >> (n - 1 - i)) & 1 for i in range(n)), bits)
            c0 = c1 = 0
            for b0, b1 in zip((0,) * (n + 1), (1,) + (0,) * (n - 1) + (1,)):
                c0, c1 = (u0, u1)[b0][c0], (u0, u1)[b1][c1]
            self.assertEqual(c0, c1)

    def test_irreversible_2_state_overwrite(self):
        t, r, s = ((0, 0), (1, 1)), {0}, 0
        self.assertTrue(all(len(set(u)) < 2 for u in t))
        for b in (0, 1, 1, 0, 1, 0, 0, 1):
            a, bset = {t[0][x] for x in r}, {t[1][x] for x in r}
            self.assertEqual((a, bset), ({0}, {1}))
            r, s = a | bset, t[b][s]
            self.assertEqual(s, b)

if __name__ == "__main__":
    unittest.main()
