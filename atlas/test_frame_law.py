"""Exact controls for individual reads versus collective parity."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import unittest


class FrameLawTest(unittest.TestCase):
    def test_adaptive_revisits(self):
        # Three frames, each three bits. A previous answer chooses which
        # frame to finish. Some branches complete only even frames.
        counts = defaultdict(Counter)
        for x in product(range(2), repeat=9):
            p, q, r = (sum(x[i:i+3]) % 2 for i in (0, 3, 6))
            if p != r:
                continue
            addresses = [0, 3, 6, 1, 2]
            addresses.extend([4, 5] if x[0] else [7, 8])
            for length in range(1, 8):
                record = tuple(x[i] for i in addresses[:length])
                counts[record][p ^ q] += 1
        for record, freq in counts.items():
            if len(record) == 7 and record[0]:
                self.assertEqual(len(freq), 1)
            else:
                self.assertEqual(freq[0], freq[1])

    def test_prior_changes_odds_without_excluding_either_law(self):
        # Two independent Bernoulli(3/4) bits, conditioned on parity.
        weights = [Counter(), Counter()]
        for i, j in product(range(2), repeat=2):
            weights[i ^ j][i] += 3**(i+j)
        self.assertTrue(all(w[0] and w[1] for w in weights))
        self.assertEqual([Fraction(w[1], sum(w.values())) for w in weights],
                         [Fraction(9, 10), Fraction(1, 2)])
