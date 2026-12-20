"""Enumerate independent incoming columns via the original pair gates."""
from collections import Counter
from itertools import permutations, product
from unittest import TestCase


def evolve(a, schedule, tail):
    for p, incoming in zip(schedule, tail):
        rows = list(zip(a, incoming))
        for i, j in enumerate(p):
            if rows[j][0] != rows[j][1]:
                rows[i] = tuple(1-u for u in rows[i])
        a = tuple(r[1] for r in rows)
    return a


class MixingTest(TestCase):
    def test_schedules(self):
        for n, k in [(2, 3), (3, 2)]:
            vectors = list(product((0, 1), repeat=n))
            for schedule in product(permutations(range(n)), repeat=k):
                groups = list(range(n))
                for p in schedule:
                    for i, j in enumerate(p):
                        groups = [groups[i] if x == groups[j] else x for x in groups]
                sig = {a: tuple(sum(a[i] for i in range(n) if groups[i] == j) % 2
                                for j in set(groups)) for a in vectors}
                for a in vectors:
                    counts = Counter(evolve(a, schedule, tail)
                                     for tail in product(vectors, repeat=k))
                    expected = 2**(n*(k-1)+len(set(groups)))
                    self.assertEqual(counts, {y: expected for y in vectors if sig[y] == sig[a]})

    def test_reused_input(self):
        p = (1, 0)
        for a, b in product(product((0, 1), repeat=2), repeat=2):
            self.assertEqual(evolve(a, [p, p], [b, b]), a)

    def test_ring_echo(self):
        for n in range(2, 7):
            p = tuple(range(1, n)) + (0,)
            for a, b in product(product((0, 1), repeat=n), repeat=2):
                self.assertEqual(evolve(a, [p]*n, [b]*n), a)
