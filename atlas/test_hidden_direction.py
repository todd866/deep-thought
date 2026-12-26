"""Exhaust the parity source and compare its record with its reverse."""
from collections import Counter
from itertools import product
import unittest

from test_circular_order import build_trace, min_rotation


class HiddenDirection(unittest.TestCase):
    def test_source_projections(self):
        for k in range(1, 12):
            source = [b for b in product((0, 1), repeat=k) if b.count(0) % 2]
            self.assertEqual(len(source), 2**(k-1))
            for i in range(k):
                counts = Counter(b[:i]+b[i+1:] for b in source)
                self.assertEqual(counts, Counter(product((0, 1), repeat=k-1)))

    def test_reverse(self):
        for k in range(1, 12):
            support = [set(), set()]
            for b in product((0, 1), repeat=k):
                support[b.count(0) % 2].add(min_rotation(build_trace(b)))
            backward = [{min_rotation(t[::-1]) for t in s} for s in support]
            self.assertTrue(support[0] & backward[0])
            if k % 2 == 0:
                self.assertTrue(support[1].isdisjoint(backward[1]))
                self.assertEqual(len(support[0] - backward[1]), 1)
            else:
                self.assertEqual(support[1], backward[1])


if __name__ == "__main__":
    unittest.main()
