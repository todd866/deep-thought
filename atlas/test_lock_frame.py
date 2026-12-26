from collections import Counter
from itertools import product
import unittest
from atlas.lock_capacity import count
from atlas.lock_frame import frame, length, read


class Frame(unittest.TestCase):
    def test_every_cut(self):
        for ranks in product(range(count(3, 6)), repeat=3):
            size = length(3, 1)
            stream = ''.join(frame(3, [i]) for i in ranks)
            for start in range(size):
                clip = stream[start:start+2*size-1]
                expected = [((-start) % size, (ranks[int(start > 0)],))]
                self.assertEqual(read(clip, 3, 1), ('forward', expected))
                self.assertEqual(read(clip[::-1], 3, 1), ('reverse', expected))

    def test_full_alphabet(self):
        for rank in range(44803):
            s = frame(10, [rank])
            self.assertEqual(read(s, 10, 1), ('forward', [(0, (rank,))]))
            self.assertEqual(read(s[::-1], 10, 1), ('reverse', [(0, (rank,))]))

    def test_large(self):
        ranks = [0, count(100, 200)-1]*50
        s = frame(100, ranks)
        self.assertEqual(len(s), 51015)
        self.assertEqual(read(s[::-1], 100, 100), ('reverse', [(0, tuple(ranks))]))
        self.assertEqual(Counter((s+'01')[i:i+3] for i in range(len(s))),
                         {'011':10203, '110':10203, '101':10203, '111':20406})
        self.assertNotIn('111111', s)

    def test_partial_and_conflict(self):
        a, b = frame(5, [0, 1]), frame(5, [2, 3])
        size = len(a)
        self.assertEqual(read((a+b+a+b)[3:-5], 5, 2),
                         ('forward', [(size-3, (2, 3)), (2*size-3, (0, 1))]))
        for bits in ('', '1111', a+a[::-1]):
            with self.assertRaises(ValueError):
                read(bits, 5, 2)
