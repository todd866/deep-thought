from fractions import Fraction as Q
from itertools import product
import unittest


def observe(x):
    return tuple((a-2*b) % 1 for a, b in zip(x, x[1:])) + (x[-1],)


def recover(y):
    x = [y[-1]]
    for z in reversed(y[:-1]):
        x.append((z+2*x[-1]) % 1)
    return tuple(reversed(x))


class BoundaryPhase(unittest.TestCase):
    def test_reversible(self):
        grid = [Q(k, 6) for k in range(6)]
        for x in product(grid, repeat=4):
            self.assertEqual(recover(observe(x)), x)

    def test_sharp(self):
        for d in (1, 2, 8, 16, 32, 100):
            y = tuple(Q(i+3, 37) % 1 for i in range(d))
            r = Q(1, 2*(2**d-1))
            z = tuple((v+r) % 1 for v in y)
            self.assertEqual((recover(z)[0]-recover(y)[0]) % 1, Q(1, 2))
            self.assertEqual(observe(recover(z)), z)

    def test_binary_branches(self):
        y = tuple(Q(i+1, 17) for i in range(10))
        ends = set()
        for bits in product((0, 1), repeat=len(y)):
            x = [Q(1, 7)]
            for b, v in zip(bits, y):
                x.append(((x[-1]-v) % 1 + b)/2)
            self.assertEqual(observe(x)[:-1], y)
            ends.add(x[-1])
        self.assertEqual(len(ends), 2**len(y))
