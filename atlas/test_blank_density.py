"""Test all prefix lengths using joint periodicity and exact ratios."""
from fractions import Fraction
from itertools import permutations, product
import unittest


def minimum(start, actions, marked):
    x, m = start, 0
    count, best = 0, Fraction(1)
    for length in range(1, len(actions)*len(actions[0])+1):
        count += x in marked and m == 0
        best = min(best, Fraction(count, length))
        m = actions[x][m]
        x = (x+1) % len(actions)
        if (x, m) == (start, 0):
            # Every longer prefix averages full cycles and a prefix.
            return best
    raise AssertionError('joint orbit did not return')


class Density(unittest.TestCase):
    def test_all_thresholds(self):
        for k in range(1, 4):
            for n in range(1, 5):
                for actions in product(permutations(range(k)), repeat=n):
                    for mask in range(1, 2**n):
                        marked = {i for i in range(n) if mask >> i & 1}
                        rates = sorted(minimum(i, actions, marked) for i in marked)
                        for rank, rate in enumerate(rates, 1):
                            self.assertGreaterEqual(rate, Fraction(rank, n*k))

    def test_tight_bound(self):
        for n in range(1, 14):
            for k in range(1, 12):
                actions = [tuple((i+1)%k for i in range(k))]+[tuple(range(k))]*(n-1)
                self.assertEqual(minimum(0, actions, {0}), Fraction(1, n*k))


if __name__ == '__main__':
    unittest.main()
