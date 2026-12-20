"""Check the density inequality independently of window geometry."""
from itertools import combinations
from unittest import TestCase


class PhaseDensityTest(TestCase):
    def test_all_graphs_through_five_vertices(self):
        for n in range(6):
            pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
            for bits in range(1 << len(pairs)):
                forbidden = [e for j, e in enumerate(pairs) if (bits >> j) & 1]
                groups = [s for s in range(1 << n)
                          if all(s & e != e for e in forbidden)]
                deficit = n-max(s.bit_count() for s in groups)
                self.assertLessEqual(len(groups)*4**deficit, 2**n*3**deficit)
                if 2*len(groups) > 2**n:
                    self.assertLessEqual(deficit, 2)

    def test_disjoint_forbidden_pairs(self):
        for n in range(2, 13, 2):
            allowed = [s for s in range(1 << n)
                       if all((s >> j) & 3 != 3 for j in range(0, n, 2))]
            self.assertEqual(len(allowed), 3**(n//2))
            self.assertEqual(max(s.bit_count() for s in allowed), n//2)

    def test_nine_dimensions(self):
        bound = 2**1023*3**511 // 4**511
        self.assertLessEqual(bound, 2**811)
        self.assertGreater(bound, 2**810)
