"""Exhaustive small models of reversible feedback and stationary evidence."""
from collections import Counter
from itertools import product
import unittest


def exchange(bits, register):
    return bits[:-1] + (sum(bits[:-1]) % 2 ^ register,), sum(bits) % 2


class TestArrowSupply(unittest.TestCase):
    def test_feedback(self):
        for n in range(2, 10):
            for target in (0, 1):
                outputs = Counter()
                for bits in product(range(2), repeat=n):
                    y, r = exchange(bits, target)
                    self.assertEqual(exchange(y, r), (bits, target))
                    self.assertEqual(sum(y) % 2, target)
                    outputs[y, r] += 1
                self.assertEqual(len(outputs), 2**n)
                self.assertEqual(set(outputs.values()), {1})
                for i in range(n):
                    marginal = Counter(y[:i]+y[i+1:] for y, r in outputs)
                    self.assertEqual(len(marginal), 2**(n-1))
                    self.assertEqual(set(marginal.values()), {2})

    def test_rotation(self):
        for size in range(1, 9):
            for odds in (3, 99):
                for length in range(1, 2*size+2):
                    paths = Counter()
                    for x in product(range(2), repeat=size):
                        paths[tuple(x[i % size] for i in range(length))] += odds**sum(x)
                    self.assertEqual(sum(paths.values()), (1+odds)**size)
                    self.assertEqual(paths[(1,)*length],
                                     odds**min(size,length)*paths[(0,)*length])
                    for path, mass in paths.items():
                        reverse = tuple(1-b for b in reversed(path))
                        self.assertLessEqual(mass, odds**size*paths[reverse])


if __name__ == '__main__':
    unittest.main()
