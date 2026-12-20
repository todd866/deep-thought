"""Exact Fraction geometry for the five-step slip walk and C5 enumeration."""
from fractions import Fraction as F
from itertools import combinations, permutations
from unittest import TestCase

EDGES = tuple(combinations(range(5), 2))
TRIANGLES = tuple(combinations(range(5), 3))


def has_closed_5walk(edges):
    adj = [{v for v in range(5) if (min(u, v), max(u, v)) in edges} for u in range(5)]
    for s in range(5):
        cur = {s}
        for _ in range(5):
            cur = {w for u in cur for w in adj[u]}
        if s in cur:
            return True
    return False


class SlipPentagonTest(TestCase):
    def test_five_step_fraction_geometry(self):
        gaps = [F(1, 1000), F(1999, 1000)] + [F(k, 10) for k in range(1, 20)]
        for x in (F(-7, 3), F(0), F(5, 4)):
            for gap in gaps:
                y, d = x + gap, gap / 5
                a, b, dev = F(4, 5) + d, F(-6, 5) + d, abs(d - F(1, 5))
                self.assertTrue(0 < d < F(2, 5) and dev < F(1, 5) and dev / 2 < F(1, 10))
                self.assertEqual((abs(a - 1), abs(b + 1), 3 * a + 2 * b), (dev, dev, gap))
                orders = set(permutations((a, a, a, b, b)))
                self.assertEqual(len(orders), 10)
                for steps in orders:
                    p = x
                    for s in steps:
                        lo, hi = sorted((p, p + s))
                        mid = (lo + 1 + hi) / 2
                        self.assertEqual((abs(mid - (lo + 1)), abs(mid - hi)), (dev / 2, dev / 2))
                        p += s
                    self.assertEqual(p, y)
        for gap in (F(0), F(2)):
            self.assertEqual((abs(F(4, 5) + gap / 5 - 1), abs(F(-6, 5) + gap / 5 + 1)), (F(1, 5), F(1, 5)))

    def test_triangle_free_closed_5walk_is_c5(self):
        found, with_walk = set(), 0
        for mask in range(1 << len(EDGES)):
            edges = frozenset(e for i, e in enumerate(EDGES) if mask & (1 << i))
            if has_closed_5walk(edges):
                with_walk += 1
                if not any((i, j) in edges and (j, k) in edges and (i, k) in edges for i, j, k in TRIANGLES):
                    found.add(edges)
        c5s = {frozenset((min(u, v), max(u, v)) for u, v in zip((0, *p), (*p, 0))) for p in permutations(range(1, 5))}
        self.assertEqual(len(c5s), 12)
        self.assertEqual(found, c5s)
        self.assertGreater(with_walk, 12)
