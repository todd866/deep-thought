"""Entropy reuse bounds for one-bit records and parity exchange between blocks."""
import math
import unittest
from collections import Counter
from itertools import permutations, product


def entropy(weights):
    total = sum(weights)
    return -sum(w / total * math.log2(w / total) for w in weights if w)


def deficit(weights):
    return 1 - entropy(weights)


def marginal(weights, bit):
    pair = [0., 0.]
    for label, w in weights.items():
        pair[(label >> bit) & 1] += w
    return pair


class TestReuseEntropy(unittest.TestCase):
    def test_all_permutations(self):
        for p in (0, 1/4, 1/2):
            reg = (1-p, p)
            initial = [reg[i & 1] / 4 for i in range(8)]
            for perm in permutations(range(8)):
                joint = {i: initial[j] for i, j in enumerate(perm)}
                out = marginal(joint, 0)
                used = sum(deficit(marginal(joint, b)) for b in (1, 2))
                self.assertLessEqual(used + deficit(out), deficit(reg) + 1e-12)
                distance = sum((joint[i] - initial[i])**2 for i in range(8))
                self.assertEqual(distance, sum((r-s)*r/2 for r, s in zip(reg, out)))
                if tuple(out) == reg:
                    self.assertEqual(distance, 0)

    def test_parity_transfer(self):
        def exchange(block, r):
            q = ((block >> 2) ^ (block >> 1)) & 1
            return (block & 6) | (q ^ r), q ^ (block & 1)

        def total_corr(block):
            return sum(entropy(marginal(block, b)) for b in range(3)) - entropy(block.values())

        for p in (0, 1/4, 1/2):
            first, second, restored = Counter(), Counter(), Counter()
            for a, b, r in product(range(8), range(8), range(2)):
                mass = (1-p, p)[r] / 64
                u, s = exchange(a, r)
                v, t = exchange(b, s)
                first[u] += mass
                second[v] += mass
                self.assertEqual(exchange(v, t), (b, s))
                self.assertEqual(exchange(u, s), (a, r))
                restored[exchange(b, r)[0]] += mass
            self.assertAlmostEqual(total_corr(first), deficit((1-p, p)))
            self.assertAlmostEqual(total_corr(second), 0)
            self.assertEqual(first, restored)

    def test_two_snapshots(self):
        for n in range(1, 8):
            mask = (1 << n) - 1
            for r in (0, 1):
                pairs = [(x, x ^ (r * mask)) for x in range(1 << n)]
                self.assertEqual(sorted(y for _, y in pairs), list(range(1 << n)))
                self.assertTrue(all((x ^ y) == r * mask for x, y in pairs))
