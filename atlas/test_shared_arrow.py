"""Count reversible exchange histories without first assigning vertex signs."""
import itertools as it
import unittest
from collections import Counter
from fractions import Fraction
from math import prod

PAIRS = tuple(it.product((None, 0, 1), repeat=2))
MARKS = tuple(p for p in PAIRS if p.count(None) == 1)
TRIANGLE = ((0, 1), (1, 2), (2, 0))
CUBE = tuple((x, x ^ i) for x in range(8) for i in (1, 2, 4) if not x & i)


def brute(n, edges, m, flip=0):
    counts = Counter()
    for marks in it.product(MARKS, repeat=n):
        signs = tuple(int(p[0] is None) for p in marks)
        for slots in it.product(PAIRS, repeat=m * len(edges)):
            if all(slots[m*i+j][signs[u]] is not None and
                   slots[m*i+j][signs[v] ^ ((flip >> i) & 1)] is not None
                   for i, (u, v) in enumerate(edges) for j in range(m)):
                counts[signs] += 1
    return counts


def weight(s, edges, m, flip=0):
    bad = sum(s[u] ^ s[v] ^ ((flip >> i) & 1) for i, (u, v) in enumerate(edges))
    return 2**len(s) * 6**(m*(len(edges)-bad)) * 4**(m*bad)


def moment(n, edges, m, probe, flip=0):
    return sum(weight(s, edges, m, flip) * (-1)**sum(s[v] for v in probe)
               for s in it.product(range(2), repeat=n))


def expansion(n, edges, m, probe, flip=0):
    # Expand the edge factors and sum out the vertex signs first.
    total = 0
    for sub in range(1 << len(edges)):
        odd = set(probe)
        for i, (u, v) in enumerate(edges):
            if sub >> i & 1:
                odd.symmetric_difference_update((u, v))
        if not odd:
            total += prod(((-1)**((flip >> i) & 1) * (6**m - 4**m)
                           if sub >> i & 1 else 6**m + 4**m)
                          for i in range(len(edges)))
    return Fraction(4**n * total, 2**len(edges))


class SharedArrowTest(unittest.TestCase):
    def test_count_unlabelled_histories(self):
        for n, edges, m, flip in ((2, ((0, 1),), 2, 0), (3, TRIANGLE, 1, 0),
                                  (3, TRIANGLE, 1, 1), (3, TRIANGLE, 0, 0)):
            expected = {s: weight(s, edges, m, flip) for s in it.product(range(2), repeat=n)}
            self.assertEqual(brute(n, edges, m, flip), expected)

    def test_observer_frame_changes(self):
        for fs in range(8):
            for r in it.product(range(2), repeat=3):
                mask = sum((r[u] ^ r[v]) << i for i, (u, v) in enumerate(TRIANGLE))
                for s in it.product(range(2), repeat=3):
                    t = tuple(x ^ y for x, y in zip(r, s))
                    self.assertEqual(weight(t, TRIANGLE, 2, fs ^ mask),
                                     weight(s, TRIANGLE, 2, fs))

    def test_signed_loop_expansion(self):
        for n, edges, tw in ((3, TRIANGLE, 0), (3, TRIANGLE, 1), (8, CUBE, 0)):
            for probe in ((), (0,), (0, n-1)):
                self.assertEqual(moment(n, edges, 2, probe, tw),
                                 expansion(n, edges, 2, probe, tw))
            self.assertEqual(moment(n, edges, 2, (0,), tw), 0)

    def test_triangle_frustration(self):
        maxima = [max(weight(s, TRIANGLE, 1, t) for s in it.product(range(2), repeat=3))
                  for t in range(8)]
        self.assertEqual(maxima, [8 * 36 * (4 if bin(t).count('1') % 2 else 6)
                                   for t in range(8)])

    def test_separate_copies_erase_preference(self):
        for s, t in it.product(range(2), repeat=2):
            self.assertEqual(sum(p[s] is not None and q[t] is not None
                                 for p, q in it.product(PAIRS, repeat=2)), 36)

    def test_no_witness_overcounts(self):
        # Two private pairs and a shared pair. Without a marker both
        # orientations may describe the very same physical history.
        distinct = labelled = 0
        for x, y, e in it.product(PAIRS, repeat=3):
            multiplicity = sum(None not in (x[s], e[s], y[t], e[t])
                               for s, t in it.product(range(2), repeat=2))
            distinct += int(multiplicity > 0)
            labelled += multiplicity
        self.assertEqual(labelled, 2 * (6 + 4) * 6**2)
        self.assertEqual(distinct, 4 * 8**2 + 4 * 6**2)

    def test_chain_correlation_and_local_signal(self):
        for m, bias in ((0, Fraction(0)), (1, Fraction(1, 5)), (2, Fraction(5, 13))):
            for n in range(2, 8):
                edges = tuple((i, i+1) for i in range(n-1))
                corr = Fraction(moment(n, edges, m, (0, n-1)), moment(n, edges, m, ()))
                self.assertEqual(corr, bias**(n-1))
