"""Enumerate actual forward permutations and optimise all 16 decoders."""
import math
from itertools import permutations, product
from collections import Counter
import unittest


def entropy(weights):
    total = sum(weights)
    return -sum(w/total * math.log2(w/total) for w in weights if w)


class TestTransfer(unittest.TestCase):
    def test_every_three_bit_permutation(self):
        counts = Counter()
        decoders = tuple(product(range(2), repeat=4))
        for forward in permutations(range(8)):
            errors = min(sum(d[y//2] != i % 2 for i, y in enumerate(forward))
                         for d in decoders)
            counts[errors] += 1
            for weights in ((1, 0), (7, 1), (1, 1), (2, 3)):
                out = [0]*4
                for i, y in enumerate(forward):
                    out[y//2] += weights[i % 2]
                self.assertAlmostEqual(2-entropy(out),
                                       (1-2*errors/8)*(1-entropy(weights)))
        self.assertEqual(counts, {0: 3456, 2: 27648, 4: 9216})

    def test_hidden_shapes(self):
        # Each shape counts preimages carrying input bit 1 at each output.
        for n in range(2, 4):
            hidden = []
            for shape in product(range(3), repeat=2**n):
                if all(shape[x]+shape[x ^ (1 << i)] == 2
                       for x in range(2**n) for i in range(n)):
                    hidden.append(shape)
            self.assertEqual(hidden, [tuple(1+a*(-1)**x.bit_count()
                                             for x in range(2**n))
                                      for a in (-1, 0, 1)])

    def test_local_vs_collective(self):
        for out in ([1, 1, 0, 0], [1, 0, 0, 1]):
            self.assertEqual(2-entropy(out), 1)
            a, b, c, d = out
            corr = entropy([a+b, c+d])+entropy([a+c, b+d])-entropy(out)
            self.assertEqual(corr, d)


if __name__ == '__main__':
    unittest.main()
