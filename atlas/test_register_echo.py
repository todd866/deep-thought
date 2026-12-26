"""Check exact periods and reversed segments in rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
import unittest
from atlas.test_register_volume import machine, push


def pack(word, residue):
    for i in reversed(word):
        residue = push(i, residue)
    return residue


def orbit(z, n):
    path = [z]
    for _ in range(n):
        path.append(machine(*path[-1]))
    return path


class Echo(unittest.TestCase):
    def test_all_splits(self):
        for size in range(5):
            for word in product(range(3), repeat=size):
                for i in range(size+1):
                    z = (pack(word[i:], Q(0)), pack(word[:i], Q(1)))
                    period = 2*(size+1)
                    path = orbit(z, period)
                    self.assertEqual(path[period], z)
                    self.assertEqual(len(set(path)), period)
                    self.assertEqual(path[i+1:2*i+2], [p[::-1] for p in reversed(path[:i+1])])

    def test_symmetric(self):
        self.assertEqual(machine(Q(0), Q(0)), (0, 0))

    def test_deep_equal_stack_lengths(self):
        for n in (1, 5, 30):
            z = pack([0]*n, Q(0)), pack([2]*n, Q(1))
            self.assertEqual(len(set(orbit(z, 4*n+2))), 4*n+2)


if __name__ == '__main__':
    unittest.main()
