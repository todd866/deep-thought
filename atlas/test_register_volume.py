"""Rational branch, gap and cylinder checks for the bounded machine."""
from fractions import Fraction as Q
import unittest


def push(i, x):
    return Q(1+11*i, 32)+x/4


def machine(x, y):
    for i in range(3):
        tail = 4*(y-push(i, Q(0)))
        if 0 <= tail <= 1:
            return push(i, x), tail
    return y, x


class Volume(unittest.TestCase):
    def test_inverse(self):
        for i in range(33):
            for j in range(33):
                x, y = Q(i, 32), Q(j, 32)
                a, b = machine(x, y)
                self.assertTrue(0 <= a <= 1 and 0 <= b <= 1)
                self.assertEqual(machine(b, a), (y, x))

    def test_area(self):
        bands = [(Q(0), Q(1))]
        for n in range(1, 8):
            bands = [(push(i, lo), push(i, hi)) for i in range(3) for lo, hi in bands]
            self.assertEqual(sum(hi-lo for lo, hi in bands), Q(3, 4)**n)
            self.assertTrue(all(a[1] < b[0] for a, b in zip(bands, bands[1:])))
            for lo, hi in bands:
                self.assertEqual(hi-lo, Q(1, 4)**n)
                x, y = Q(1, 2), (lo+hi)/2
                for _ in range(n):
                    x, y = machine(x, y)
                self.assertEqual(y, Q(1, 2))

    def test_perpetual(self):
        # Opposite alternating words on the two sides give a two-cycle.
        x = (push(0, push(2, Q(0)))) * Q(16, 15)
        y = push(2, x)
        self.assertNotEqual(x, y)
        self.assertEqual(machine(x, y), (y, x))
        self.assertEqual(machine(y, x), (x, y))


if __name__ == '__main__':
    unittest.main()
