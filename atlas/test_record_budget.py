"""Enumerate the joint output of a noisy register and a chain."""
from collections import Counter
from itertools import product
from math import log2
import unittest


class RecordBudget(unittest.TestCase):
    def test_noisy_exchange(self):
        for weights in [(1, 0), (1, 1), (9, 1), (3, 0, 1), (1, 2, 3, 4)]:
            n = len(weights)
            for d in (2, 3, 5):
                joint, network = Counter(), Counter()
                for x in product(range(n), repeat=d):
                    old = (sum(x[::2]) - sum(x[1::2])) % n
                    for k, w in enumerate(weights):
                        y = ((x[0] + k - old) % n,) + x[1:]
                        joint[y, old] += w
                        network[y] += w
                for y, count in network.items():
                    for r in range(n):
                        self.assertEqual(n * joint[y, r], count)
                for i in range(d):
                    marginal = Counter()
                    for y, count in network.items():
                        marginal[y[:i] + y[i+1:]] += count
                    self.assertEqual(len(marginal), n**(d-1))
                    self.assertEqual(set(marginal.values()), {n * sum(weights)})
                def entropy(counts):
                    total = sum(counts)
                    return -sum(w/total * log2(w/total) for w in counts if w)
                self.assertAlmostEqual(d * log2(n) - entropy(network.values()),
                                       log2(n) - entropy(weights))
