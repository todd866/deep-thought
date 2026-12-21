"""Enumerate compatible dynamics directly, without using the splice algorithm."""
from collections import defaultdict
from itertools import permutations, product
import unittest


def records(p, bits, size):
    result = []
    for x in range(len(p)):
        word = ""
        for _ in range(size):
            word += bits[x]
            x = p[x]
        result.append(word)
    return tuple(result)


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


class ClipSurgery(unittest.TestCase):
    def test_all_pointwise_completions(self):
        # State renaming puts all zero labels first without loss.
        for m in range(1, 7):
            for ones in range(m + 1):
                bits = "0" * (m - ones) + "1" * ones
                groups = defaultdict(set)
                for p in permutations(range(m)):
                    words = records(p, bits, m + 1)
                    permanent = sum(1 << x for x, w in enumerate(words) if "0" not in w)
                    for n in range(1, m + 2):
                        groups[tuple(w[:n] for w in words)].add(permanent)
                for clips, possible in groups.items():
                    clean = sum(1 << x for x, w in enumerate(clips) if "0" not in w)
                    edge = "1" * (len(clips[0]) - 1) + "0"
                    expect = set(subsets(clean)) if edge in clips else {clean}
                    self.assertEqual(possible, expect, clips)

    def test_stationary_budget(self):
        for m in range(1, 10):
            for bits in product("01", repeat=m):
                p = tuple(range(1, m)) + (0,)
                words = records(p, bits, m + 3)
                for n in range(1, m + 3):
                    starts = sum(w.startswith("0" + "1"*n) for w in words)
                    clean = sum(w.startswith("1"*n) for w in words)
                    longer = sum(w.startswith("1"*(n+1)) for w in words)
                    self.assertEqual(starts, clean - longer)
                    self.assertLessEqual(n*starts + longer, bits.count("1"))

    def test_same_starts_different_lifetimes(self):
        n, m = 100, 10000
        bits = "0" + "1" * (m-1)
        long = tuple(range(1, m)) + (0,)
        # Map the last n-1 positions, those approaching the error, to
        # the short cycle and freeze the remaining positions.
        q = (m-n+1,) + tuple(range(1, m-n+1)) + tuple(range(m-n+2, m)) + (0,)
        self.assertEqual(sorted(q), list(range(m)))
        self.assertEqual(records(long, bits, n), records(q, bits, n))
        self.assertEqual(sum(i == x for i, x in enumerate(q)), m-n)
