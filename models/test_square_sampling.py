"""Synthetic controls for the finite-record comparison."""
from itertools import product
from fractions import Fraction as F
import unittest

if __package__:
    from .square_sampling import assess, radius
    from .square_clock import answers
else:
    from square_sampling import assess, radius
    from square_clock import answers


def fixture(repeats, perfect=False):
    for i, j, a, _ in product(range(3), range(3), range(4), range(repeats)):
        row, col = answers(i, j, a, a)
        if perfect and row[j] != col[i]:
            # Deliberately nonlocal control. Match by changing two column bits.
            col = tuple(x ^ int(k != (i+1)%3) for k, x in enumerate(col))
        yield i, j, row, col


class RecordTests(unittest.TestCase):
    def test_controls(self):
        self.assertEqual(assess(fixture(1))['excluded'], ())
        self.assertEqual(assess(fixture(150))['excluded'], (1, 2, 3))
        self.assertEqual(assess(fixture(150, True))['excluded'], (1, 2, 3, 4))

    def test_bad_records(self):
        valid = list(fixture(1))
        for records in ([], valid[1:], valid+[(0, 0, (0, 0, 0), (0, 0, 0))],
                        valid+[(3, 0, (0, 0, 0), (1, 0, 0))]):
            with self.assertRaises(ValueError):
                assess(records)

    def test_round_outward(self):
        for n in (1, 9, 500, 10**12):
            self.assertGreaterEqual(radius(n, 9)**2, F(9, 2*n))
