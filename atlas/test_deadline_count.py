import unittest
from itertools import combinations_with_replacement
from atlas.deadline_count import loads
from atlas.test_record_schedule import build


class DeadlineCount(unittest.TestCase):
    def test_against_reversible_machines(self):
        for n in range(1, 5):
            for ds in combinations_with_replacement(range(1, 6), n):
                for m in (2, 3, 4):
                    counts = build(ds, m)
                    matched = counts.pop((0,)*n)
                    self.assertEqual(loads(reversed(ds), m), (matched, max(counts.values())))

    def test_long_period(self):
        period = 10**100
        self.assertEqual(loads([period]*100).states, 1+(2**100-1)*period)
        self.assertEqual(loads([1, period]).states, 2*period-1)
        self.assertEqual(loads([256, 1024]), (1537, 1537))
        self.assertEqual(loads([1, 1024]).binary_cells, 11)
        self.assertEqual(loads([1]).binary_cells, 1)

    def test_invalid(self):
        for ds, m in (([], 2), ([0], 2), ([1.5], 2), ([True], 2), ([2], 1)):
            with self.assertRaises(ValueError):
                loads(ds, m)
