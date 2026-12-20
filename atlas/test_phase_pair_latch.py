"""Exhaust every permutation wiring and local gate order through four rows."""
from itertools import product, permutations
from unittest import TestCase


def fire(rows, wiring, order):
    x = list(rows)
    for i in order:
        a, b = x[wiring[i]]
        if a != b:
            u, v = x[i]
            x[i] = 1-u, 1-v
    return tuple(x)


class PairLatchTest(TestCase):
    def test_networks(self):
        for n in range(1, 5):
            orders = list(permutations(range(n)))
            masks = [set(i for i in range(n) if m >> i & 1) for m in range(2**n)]
            for wiring in orders:
                conserved = masks.copy()
                for x in product(product((0, 1), repeat=2), repeat=n):
                    y = fire(x, wiring, range(n))
                    self.assertEqual(fire(y, wiring, range(n)), x)
                    self.assertTrue(all(fire(x, wiring, order) == y for order in orders))
                    conserved = [s for s in conserved if
                                 sum(x[i][0]-y[i][1] for i in s) % 2 == 0]
                self.assertEqual(conserved, [s for s in masks if {wiring[i] for i in s} == s])
