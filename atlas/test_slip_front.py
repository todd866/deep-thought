"""Compare an autonomous reversible completion to the scheduled sweep."""
from itertools import product
import unittest
from atlas.test_slip_duplex import PREP, step


def clock(x):
    return max((j+1 for j, p in enumerate(x) if p not in PREP), default=0)


def autonomous(x):
    t = clock(x)
    initial = x
    for j in reversed(range(t)):
        initial = step(initial, j, True, -1)
    if clock(initial):
        return x
    return initial if t == len(x) else step(x, t, True)


class Front(unittest.TestCase):
    def test_global_permutation(self):
        for n in range(1, 5):
            self.assertEqual(len({autonomous(x) for x in product(range(14), repeat=n)}), 14**n)

    def test_sweeps(self):
        for n in range(1, 7):
            states = set()
            for x in product(PREP, repeat=n):
                y = x
                for t in range(n+1):
                    self.assertEqual(clock(y), t)
                    states.add(y)
                    expected = step(y, t, True) if t < n else x
                    self.assertEqual(autonomous(y), expected)
                    y = expected
            self.assertEqual(len(states), (n+1)*4**n)

    def test_remote_dependency(self):
        for n in range(2, 101):
            b = autonomous((2,)*n)
            a = (2,) + b[1:]
            self.assertEqual(a[1:], b[1:])
            self.assertTrue(all(p != q for p, q in zip(autonomous(a)[1:], autonomous(b)[1:])))
