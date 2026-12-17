"""Exact checks for a single leaking triple."""
from fractions import Fraction as F
from itertools import product
import unittest


class Leak(unittest.TestCase):
    def test_odd_terms_after_squaring(self):
        # Pauli labels I,X,Y,Z as 0,1,2,3. Product labels add by XOR.
        odd = [(0, *t) for t in product((1, 2, 3), repeat=3)]
        even = list(product((1, 2, 3), repeat=4))
        survivors = set()
        for u, v in product(odd, even):
            if sum(a != b and a*b != 0 for a, b in zip(u, v)) % 2:
                continue  # anticommutator vanishes
            label = tuple(a ^ b for a, b in zip(u, v))
            self.assertNotEqual(label[0], 0)
            survivors.add(sum(x != 0 for x in label[1:]))
        self.assertEqual(survivors, {0, 2})

    def test_cancellation_without_privacy_on_t(self):
        kept = []
        for label in product(range(4), repeat=4):
            weight = sum(x != 0 for x in label)
            if weight == 1 or weight % 2 != int(label[0] != 0):
                continue
            if 2-sum(x != 0 for x in label[1:]):
                kept.append(label)
        self.assertEqual(kept, [(0, 0, 0, 0)])

    def test_purity(self):
        for n in range(1, 26):
            for a in range(n+1):
                for b in range(n-a+1):
                    counts = [a, b, n-a-b]
                    least = max(0, 2*max(counts)-n)
                    self.assertLessEqual(2*sum(x*x for x in counts), n*n+least*least)
                    if 0 in counts:
                        self.assertEqual(2*sum(x*x for x in counts), n*n+least*least)

    def test_equality_example(self):
        d, e = F(3, 5), F(1, 2)
        spectrum = [(1+e)/2, (1-e)/2]
        j = d*d*sum(x*x for x in spectrum)
        self.assertEqual(j, F(9, 40))
        self.assertEqual(2*j-d*d, (d*e)**2)
        self.assertEqual((1+d*e)/2, F(65, 100))
