"""Enumerate inverse label sets and independently run the forward selector."""
import unittest
from itertools import combinations, product
from collections import Counter
from math import log2


def edge_error(d, n):
    return max(abs(d[x]+d[x ^ (1 << i)]) for x in range(2**n) for i in range(n))


def forward(w, r, selector):
    if not selector:
        return w, r, selector
    bit = w.bit_count() % 2
    return w ^ (bit ^ r), bit, selector


class TestHiddenTransfer(unittest.TestCase):
    def test_threshold_is_sharp(self):
        for n in (2, 3):
            size = 2**n
            partial = []
            for ones in combinations(range(2*size), size):
                counts = Counter(j//2 for j in ones)
                d = [counts[x]-1 for x in range(size)]
                leak = edge_error(d, n)
                if 0 < sum(map(abs, d)) < size:
                    partial.append(leak)
                if leak < 1:
                    self.assertEqual(d, [d[0]*(-1)**x.bit_count() for x in range(size)])
            self.assertEqual(min(partial), 1)

    def test_hidden_switch(self):
        for n in range(1, 9):
            size = 2**n
            for weights in ((1, 0), (1, 3), (5, 5), (2, 7)):
                out = Counter()
                for x, r, s in product(range(size), range(2), range(2)):
                    y = forward(x, r, s)
                    self.assertEqual(forward(*y), (x, r, s))
                    out[y[0]] += weights[r]
                d = [out[x]-2*sum(weights) for x in range(size)]
                self.assertEqual(edge_error(d, n), 0)
                self.assertEqual(set(map(abs, d)), {abs(weights[1]-weights[0])})
                if weights == (1, 0):
                    deficit = sum((v/2)*log2(v/2) for v in out.values())/size
                    self.assertAlmostEqual(deficit, 0.18872187554086717)


if __name__ == '__main__':
    unittest.main()
