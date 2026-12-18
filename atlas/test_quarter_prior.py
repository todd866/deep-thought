"""Grid sanity check for the continuous cue and winding construction."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import tau
import unittest

from atlas.test_quarter_noise import wheel


def ramp(t):
    u = min(1, max(0, t))
    return u*u*(3-2*u)


def sample(m, j, b, t):
    turns = j/m*(ramp(t)-ramp(t-1)) + b*ramp(t-2-j)
    return tuple(round(x, 10) for x in wheel(0.4, tau*turns))


class PriorTest(unittest.TestCase):
    def test_feedback(self):
        for m in (2, 3, 4, 5, 100):
            tags = {sample(m, j, 0, 1): j for j in range(m)}
            for j, b in product(range(m), range(2)):
                slot = tags[sample(m, j, b, 1)]
                self.assertEqual(slot, j)
                self.assertEqual(sample(m, j, b, slot+2.5) != sample(m, j, b, 0), bool(b))

    def test_optimal_grid_pair(self):
        for m in (2, 3, 4, 5):
            grid = [i/4 for i in range(4*(m+2)+1)]
            rows = [(b, [sample(m, j, b, t) for t in grid])
                    for j, b in product(range(m), range(2))]

            def score(pair):
                counts = defaultdict(Counter)
                for b, row in rows:
                    counts[tuple(row[i] for i in pair)][b] += 1
                return sum(max(c.values()) for c in counts.values())

            pairs = combinations_with_replacement(range(len(grid)), 2)
            self.assertEqual(max(map(score, pairs)), m+2)
