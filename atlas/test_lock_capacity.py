from collections import Counter
from math import log2
import unittest
from atlas.lock_capacity import count, decode, encode


class Capacity(unittest.TestCase):
    def test_all_messages(self):
        self.assertEqual(count(10, 20), 44803)
        # Every following codeword begins with 01, so this covers every join.
        for i in range(44803):
            w = encode(10, i)
            self.assertEqual(decode(w), i)
            self.assertEqual(len(w), 50)
            self.assertTrue(w.startswith('01'))
            s = w+'01'
            self.assertNotIn('111111', s)
            self.assertEqual(Counter(s[j:j+3] for j in range(50)),
                             {'111':20, '110':10, '101':10, '011':10})

    def test_coefficients(self):
        coeff = [1]
        for n in range(1, 101):
            old = [0]*3+coeff+[0]*3
            coeff = [sum(old[i:i+4]) for i in range(3*n+1)]
            self.assertEqual(count(n, 2*n), coeff[2*n])
        self.assertEqual(count(100, 200).bit_length()-1, 180)
        self.assertEqual(count(1000, 2000).bit_length()-1, 1845)

    def test_reject(self):
        for s in ('', '1', '011', '0111111', '0101111111', '0111a'):
            with self.assertRaises(ValueError):
                decode(s)
        for i in (-1, 44803):
            with self.assertRaises(ValueError):
                encode(10, i)

    def test_rate(self):
        r = 1.521379706804568
        z = sum(r**i for i in range(4))
        p = [r**i/z for i in range(4)]
        self.assertAlmostEqual(sum(i*x for i, x in enumerate(p)), 2)
        rate = -sum(x*log2(x) for x in p)/5
        self.assertAlmostEqual(rate, 0.370457198815, places=11)
        self.assertAlmostEqual(rate, log2(z/r**2)/5)
