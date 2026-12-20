"""Horizon-hint coverage masks and minimum covers for octal-separated oscillators."""
from collections import deque
from itertools import combinations
import math
import unittest

BUDGET = 0.04


def horizon_loss(omegas, t, measured):
    return sum(math.sin(w * t) ** 2 for i, w in enumerate(omegas) if i not in measured)


def coverage_mask(omegas, times, measured):
    return sum(1 << j for j, t in enumerate(times) if horizon_loss(omegas, t, measured) <= BUDGET)


def min_cover(masks, full):
    dist, queue = {0: 0}, deque([0])
    while queue:
        cur = queue.popleft()
        if cur == full:
            return dist[cur]
        for mask in masks:
            nxt = cur | mask
            if nxt not in dist:
                dist[nxt] = dist[cur] + 1
                queue.append(nxt)
    return None


class HorizonHintsTest(unittest.TestCase):
    def test_classify_horizon_subsets(self):
        for n in range(1, 7):
            omegas = tuple((math.pi / 2) * (8 ** -i) for i in range(n))
            times = tuple(8 ** j for j in range(n))
            for k in range(n + 1):
                subsets = [frozenset(sub) for sub in combinations(range(n), k)]
                masks = frozenset(coverage_mask(omegas, times, s) for s in subsets)
                self.assertEqual(masks, {m for m in range(1 << n) if m.bit_count() == k})
                for s in subsets:
                    self.assertEqual(coverage_mask(omegas, times, s), sum(1 << i for i in s))
                    for j, t in enumerate(times):
                        loss = horizon_loss(omegas, t, s)
                        self.assertTrue(loss <= BUDGET if j in s else loss >= 1.0)
                for h in range(1 << n):
                    worst = min(
                        max((horizon_loss(omegas, times[j], s) for j in range(n) if (h >> j) & 1), default=0.0)
                        for s in subsets)
                    self.assertTrue(worst <= BUDGET if h.bit_count() <= k else worst >= 1.0)
                    self.assertEqual(any((h & m) == h for m in masks), h.bit_count() <= k)

    def test_exact_min_cover(self):
        for n in range(1, 7):
            omegas = tuple((math.pi / 2) * (8 ** -i) for i in range(n))
            times, full = tuple(8 ** j for j in range(n)), (1 << n) - 1
            for k in range(n + 1):
                masks = frozenset(coverage_mask(omegas, times, frozenset(s)) for s in combinations(range(n), k))
                self.assertEqual(min_cover(masks, full), None if k == 0 else math.ceil(n / k))


if __name__ == "__main__":
    unittest.main()
