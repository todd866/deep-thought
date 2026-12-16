"""Exact finite partitions and observation deadlines for the two-rotor pad."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .square_rotors import record, label, stream, table, pad
else:
    from square_rotors import record, label, stream, table, pad


class RotorTests(unittest.TestCase):
    def test_fixed_cuts(self):
        for i in range(16):
            base = record(F(i,16),8)
            for offset in (F(1,2),F(999,1000)):
                self.assertEqual(record((i+offset)/16,8),base)
        for n in range(1,9):
            groups = Counter(record(F(i,16),n) for i in range(16))
            self.assertEqual(len(groups),2*n)
            if n==7:
                self.assertEqual(max(groups.values()),2)

    def test_causal_release(self):
        for j,n in enumerate((1,4,5,8),1):
            self.assertTrue(table(n,j))
            with self.assertRaises(ValueError):
                table(n-1,j)
        with self.assertRaises(ValueError):
            pad(7,(0,)*7,(0,)*7)

    def test_phase_margin(self):
        margin = F(1,32)
        for i in range(16):
            x = F(2*i+1,32)
            for delta in (-margin+F(1,10000),margin-F(1,10000)):
                self.assertEqual(record(x+delta,8),record(x,8))
            y = x+2*margin
            self.assertEqual(record(x+margin,8),record(y-margin,8))
            self.assertNotEqual(record(x,8),record(y,8))

    def test_all_pad_words(self):
        words = Counter()
        for i,j in product(range(16),repeat=2):
            w = stream(F(i,16),F(j,16))
            self.assertEqual((w[::2],w[1::2]),(label(i),label(j)))
            words[w] += 1
        self.assertEqual(words,Counter(product((0,1),repeat=8)))
