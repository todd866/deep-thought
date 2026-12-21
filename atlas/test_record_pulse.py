"""Finite enumeration of autonomous readout windows."""
from collections import Counter
from itertools import product, permutations
import unittest


class RecordPulse(unittest.TestCase):
    def test_ring(self):
        for n, size in ((2, 5), (3, 3), (4, 3)):
            hist = Counter()
            for a in product(range(n), repeat=size):
                for pads in product(range(n), repeat=size):
                    mobile = a
                    for t in range(2*size-1):
                        for d in range(1, size):
                            value = (mobile[d] + sum(pads[:d])) % n
                            hist[d, t, a[0], value] += 1
                        mobile = tuple((u-v) % n for u, v in zip(mobile, pads))
                        mobile = mobile[-1:] + mobile[:-1]
            for d in range(1, size):
                for t, r, b in product(range(2*d+1), range(n), range(n)):
                    expected = n**(2*size-2) if t != d else (r == b)*n**(2*size-1)
                    self.assertEqual(hist[d, t, r, b], expected)

    def test_all_four_state_permutations(self):
        labels = list(product(range(2), repeat=4))
        for perm, source, read in product(permutations(range(4)), labels, labels):
            errors = []
            for _ in range(5):
                errors.append(sum(x != y for x, y in zip(source, read)))
                read = tuple(read[i] for i in perm)
            for a, b, c in ((0, 1, 2), (0, 2, 4), (1, 2, 3), (2, 3, 4)):
                self.assertLessEqual(abs(errors[a]-errors[c]), 2*errors[b])

    def test_balanced_sharp_example(self):
        source = {0, 1, 2, 5, 10, 11}
        reader = {0, 1, 2, 3, 4, 6}
        for t, expected in enumerate((3, 5, 5)):
            for bit in (False, True):
                self.assertEqual(sum(((i+t) % 12 in reader) == bit
                                     for i in range(12) if (i in source) == bit), expected)
