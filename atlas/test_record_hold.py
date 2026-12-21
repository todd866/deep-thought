"""Sharp finite ensembles and independent small-permutation checks."""
from collections import Counter
from itertools import product, permutations
from math import log2
import unittest


def cycle(state, width, stable):
    active, bit, j = state
    return active, bit ^ (active and j == 0 and not stable), (j + 1) % width


def reading(state, stable):
    active, bit, j = state
    return bit ^ (active and stable and j == 0)


def target(state, stable):
    active, bit, _ = state
    return bit ^ (active and not stable)


class Hold(unittest.TestCase):
    def test_sharp_prepared_ensembles(self):
        for length, stable in product((1, 2, 3, 8, 31, 1000), (False, True)):
            width = length + stable
            space = list(product(range(2), range(2), range(width)))
            self.assertEqual(set(space), {cycle(x, width, stable) for x in space})
            start = Counter()
            divergence = 0.
            for x in space:
                active, _, j = x
                if active and j:
                    continue
                weight = width if active else 1
                r = target(x, stable)
                start[r, reading(x, stable)] += weight
                divergence += weight * log2(weight) / len(space)
                if not active:
                    self.assertEqual(reading(x, stable), r)
                    self.assertEqual(reading(cycle(x, width, stable), stable), r)
                    continue
                y = x
                for _ in range(length):
                    y = cycle(y, width, stable)
                    self.assertEqual(reading(y, stable), r)
                    if stable:
                        self.assertEqual(target(y, stable), r)
                self.assertNotEqual(reading(cycle(y, width, stable), stable), r)
            self.assertEqual(start, Counter({k: width for k in product(range(2), repeat=2)}))
            self.assertAlmostEqual(divergence, log2(width)/2)

    def test_packing_all_four_state_systems(self):
        bits = list(product(range(2), repeat=4))
        for f, r, c in product(permutations(range(4)), bits, bits):
            stable = all(r[f[i]] == r[i] for i in range(4))
            valid = set(range(4))
            for length in range(1, 6):
                valid = {
                    i for i in valid if c[self.advance(f, i, length)] == r[i]}
                changes = sum(r[i] != c[i] for i in valid)
                self.assertLessEqual(len(valid) + (length + stable - 1)*changes, 4)

    @staticmethod
    def advance(f, i, length):
        for _ in range(length):
            i = f[i]
        return i
