"""Exact rational checks of the three-symbol analogue register."""
from fractions import Fraction as Q
from itertools import product
import unittest


def write(i, x):
    return (1 + 11*i)/Q(32) + x/4


def read(x):
    return (x >= Q(1, 3)) + (x >= Q(2, 3))


class Analog(unittest.TestCase):
    def test_forward_and_inverse(self):
        for word in product(range(3), repeat=6):
            x = Q(1, 2)
            for i in word:
                x = write(i, x)
            for i in reversed(word):
                self.assertEqual(read(x), i)
                x = 4*(x-write(i, Q(0)))
            self.assertEqual(x, Q(1, 2))

    def test_dial(self):
        for n in range(3, 13):
            for m in range(1, n//2+1):
                for d in range(m+1, n):
                    for sign in (-1, 1):
                        for noise in (-Q(1, 32), Q(1, 32)):
                            x = Q(0)
                            for t in range(4*n):
                                phase = t*sign*d % (2*n)
                                a, b = phase < n, (phase-m) % (2*n) < n
                                if t and a == b and read(x) != 0:
                                    self.assertEqual(1 if (read(x) == 1) == a else -1, sign)
                                i = 0 if a == b else 1 if a else 2
                                x = write(i, x) + noise
                                self.assertTrue(0 <= x <= 1)
                                self.assertEqual(read(x), i)

    def test_history_collision(self):
        a, b = Q(0), Q(1)
        for i in (0, 2):
            a, b = write(i, a), write(i, b)
        self.assertEqual(a+Q(1, 32), b-Q(1, 32))
        self.assertEqual(read(a+Q(1, 32)), 2)


if __name__ == '__main__':
    unittest.main()
