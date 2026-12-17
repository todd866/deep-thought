"""Check the complete histogram independently of the shell formula."""
from fractions import Fraction as F
import unittest


class FoldReadout(unittest.TestCase):
    def test_power_maps(self):
        for power in [1, 2, 3]:
            edges = [F(1), F(0)]
            for n in range(41):
                bins = [(a-b, a**power-b**power)
                        for a, b in zip(edges, edges[1:])]
                self.assertEqual(sum(p for p,w in bins), 1)
                self.assertEqual(sum(w for p,w in bins), 1)
                gain = sum(p*p/w for p,w in bins)
                expected = [None, 1, 1+F(n,3), 2**n+F(2,7)*(2**n-1)]
                self.assertEqual(gain, expected[power])
                edges.insert(-1, edges[-2]/2)
