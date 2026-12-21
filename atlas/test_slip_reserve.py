"""Finite permutation witness using disjoint swaps with unused memory."""
from itertools import product
import unittest
from atlas.test_slip_relays import advance


def fastest(tail):
    a, b = ((2,)+tail+(2,), 1, (1,)), ((0,)+tail+(2,), 1, (1,))
    for _ in range(3):
        a, b = advance(*a), advance(*b)
    return a[0][3] != b[0][3]


class Reserve(unittest.TestCase):
    def test_swaps(self):
        tails = list(product(range(14), repeat=3))
        good = set(filter(fastest, tails))
        self.assertEqual(len(good), 14*8**2)
        for size, allowed in [(3, 1), (4, 1), (6, 2), (7, 2), (8, 8)]:
            bad = list(product(set(tails)-good, range(allowed)))
            free = list(product(good, range(allowed, size)))
            self.assertEqual(len(bad) <= len(free), 49*allowed <= 16*size)
            if len(bad) > len(free):
                continue
            swaps = dict(zip(bad, free))
            swaps.update({v:k for k, v in swaps.items()})
            for z in product(tails, range(size)):
                dest = swaps.get(z, z)
                self.assertEqual(swaps.get(dest, dest), z)
                if z[1] < allowed:
                    self.assertIn(dest[0], good)

    def test_threshold(self):
        self.assertLess(4**300 * 2**242, 7**300)
        self.assertLessEqual(7**300, 4**300 * 2**243)
