"""Independent reversible dynamics and finite search for smaller writers."""
from itertools import permutations, product
from math import log2
import unittest


def tick(offset, hidden, length):
    if hidden is None:
        return (0, (offset, 0)) if offset else (0, None)
    old, phase = hidden
    phase = (phase + 1) % length
    if offset == phase == 0:
        return old, None
    return offset, (old, phase)


def possible(m, length, width):
    # Observed offset is index // width. Start with hidden index zero.
    for perm in permutations(range(m * width)):
        states = list(range(0, m * width, width))
        for _ in range(length):
            states = [perm[i] for i in states]
            if max(states) >= width:
                break
        else:
            return True
    return False


class TestBatch(unittest.TestCase):
    def test_permutation_and_reset(self):
        for m, length in product((2, 3, 4, 8), (1, 2, 3, 5, 16)):
            hidden = [None, *product(range(1, m), range(length))]
            states = set(product(range(m), hidden))
            self.assertEqual({tick(*x, length) for x in states}, states)
            occupied = set()
            for offset in range(m):
                x = offset, None
                for _ in range(length):
                    x = tick(*x, length)
                    self.assertEqual(x[0], 0)
                    occupied.add(x[1])
                self.assertEqual(tick(*x, length), (offset, None))
            self.assertEqual(occupied, set(hidden))

    def test_small_optima(self):
        for m, length in ((2, 1), (2, 2), (2, 3), (3, 1)):
            width = 1 + (m-1)*length
            for h in range(1, width):
                self.assertFalse(possible(m, length, h))
            self.assertTrue(possible(m, length, width))

    def test_parallel(self):
        for k, length in product((2, 8, 100), (2, 10, 1024)):
            joint = log2(1+(2**k-1)*length)
            self.assertLess(joint, k*log2(1+length))
            self.assertLessEqual(joint, k+log2(length))
