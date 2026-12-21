"""Independent exact grid search for small antipodal codes."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import unittest


def optimum(taps, losses, n=16):
    # All subsets are covered up to translation by anchoring one point at 0.
    ok = {k for k in range(n) if sum(h*k % n == n//2 for h in taps) > losses}

    def extend(pool):
        best = 0
        while len(pool) > best:
            i = pool.pop()
            best = max(best, 1 + extend({j for j in pool if (j-i) % n in ok}))
        return best

    return 1 + extend(ok.copy())


class HarmonicBackup(unittest.TestCase):
    def test_small(self):
        for taps in combinations_with_replacement(range(1, 9), 4):
            counts = Counter(h & -h for h in taps)
            for s in range(5):
                self.assertEqual(optimum(taps, s), 2**sum(c > s for c in counts.values()),
                                 (taps, s))

    def test_six(self):
        self.assertEqual(optimum((1, 2, 4, 8, 16, 32), 1, 64), 1)
        taps = (1, 3, 2, 6, 4, 12)
        for retained in combinations(taps, 5):
            for i, j in combinations(range(8), 2):
                self.assertTrue(any(h*(i-j) % 8 == 4 for h in retained))
