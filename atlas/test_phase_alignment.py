"""At minimum capacity even unequal phase weights must agree."""
from itertools import product
from math import gcd
from unittest import TestCase


def possible(n, weights, add):
    sums = [0]
    for w in weights:
        sums += [add(x, w) for x in sums]
    seen = {}
    for mask, x in enumerate(sums):
        decision = mask.bit_count() > n // 2
        if seen.setdefault(x, decision) != decision:
            return False
    return True


class AlignmentTest(TestCase):
    def test_only_equal_generators_at_capacity(self):
        for n in (1, 3, 5):
            length = n + 1
            solutions = {
                w for w in product(range(length), repeat=n)
                if possible(n, w, lambda a, b: (a + b) % length)
            }
            self.assertEqual(solutions, {(i,) * n for i in range(length) if gcd(i, length) == 1})

    def test_same_size_different_group(self):
        self.assertFalse(any(possible(3, w, int.__xor__) for w in product(range(4), repeat=3)))

    def test_spare_capacity_allows_unequal_weights(self):
        self.assertTrue(possible(3, (2, 2, 3), lambda a, b: (a + b) % 8))
