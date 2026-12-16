"""Check horizon and sparse orientation tests by exhaustive simulation."""
from collections import Counter
from fractions import Fraction as F
import unittest

if __package__:
    from .square_horizon import compare, histories, overlap, success
    from .square_clock import sequence
else:
    from square_horizon import compare, histories, overlap, success
    from square_clock import sequence


class HorizonTests(unittest.TestCase):
    def test_overlap(self):
        for q in range(2, 10):
            for k in range(1, 6 if q <= 4 else 4):
                for d in range(q):
                    words = list(histories(k, 3*k+2, d, q))
                    for m in (*range(k+2), 2*k+2):
                        n = k+m
                        expected = success(k, m, d, q)
                        self.assertEqual(compare((w[:n] for w in words), range(n)),
                                         expected, (q, k, d, m))

    def test_period_and_pairs(self):
        for k in range(2, 6):
            period = 2*(k+1)
            for d in range(4):
                words = list(histories(k, period+k, d))
                for w in words:
                    self.assertEqual(w[:k], w[period:])
                    self.assertEqual(tuple(sequence(w[:k], period+k, d)), w)
                for t in range(period):
                    counts = Counter((w[0], w[t]) for w in words)
                    self.assertEqual(counts, Counter((w[t], w[0]) for w in words))
                    if t not in (0, k+1):
                        self.assertEqual(set(counts.values()), {4**(k-2)})

    def test_sparse(self):
        for k in range(2, 6):
            for d in range(4):
                words = list(histories(k, k+2, d))
                self.assertEqual(compare(words, (0, k, k+1)), F(3, 4))
                positives = sum((w[-1]+w[0])%4 == (2*w[1])%4 for w in words)
                self.assertEqual(2*positives, len(words))

    def test_bad_inputs(self):
        for args in [(0, 2), (2, -1), (2, 1, 0, 1)]:
            with self.assertRaises(ValueError):
                overlap(*args)
