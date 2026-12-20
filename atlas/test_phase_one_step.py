"""Enumerate the two-column gates directly and count each visible outcome."""
from collections import Counter
from itertools import permutations, product
from unittest import TestCase


class OneStepTest(TestCase):
    def test_all_wirings(self):
        for n in range(1, 6):
            vectors = list(product((0, 1), repeat=n))
            for wiring in permutations(range(n)):
                groups = list(range(n))
                for i, j in enumerate(wiring):
                    groups = [groups[i] if g == groups[j] else g for g in groups]
                signatures = {a: tuple(sum(a[i] for i in range(n) if groups[i] == j) % 2
                                       for j in sorted(set(groups))) for a in vectors}
                for a in vectors:
                    counts = Counter()
                    for b in vectors:
                        rows = list(zip(a, b))
                        for i, j in enumerate(wiring):
                            if rows[j][0] != rows[j][1]:
                                rows[i] = tuple(1-u for u in rows[i])
                        counts[tuple(r[1] for r in rows)] += 1
                    self.assertEqual(counts, {y: 2**len(set(groups)) for y in vectors
                                              if signatures[y] == signatures[a]})
