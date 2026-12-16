"""Exact distributions over uniform initial states, no Monte Carlo."""
from collections import Counter
from itertools import product
import unittest

if __package__:
    from .square_clock import answers, law, omit, recover, residual, sequence, tick, undo
else:
    from square_clock import answers, law, omit, recover, residual, sequence, tick, undo


class ClockTests(unittest.TestCase):
    def test_inverse(self):
        for k in range(1, 6):
            for w in product(range(4), repeat=k):
                for d, coupled in product(range(4), range(2)):
                    self.assertEqual(undo(tick(w, d, coupled), d, coupled), w)
                    self.assertEqual(tick(undo(w, d, coupled), d, coupled), w)

    def test_recover_and_score(self):
        for i, j, a in product(range(3), range(3), range(4)):
            row, col = answers(i, j, a, a)
            self.assertEqual((sum(row)%2, sum(col)%2), (0, 1))
            self.assertEqual(recover(i, row, 0), a)
            self.assertEqual(recover(j, col, 1), a)
            self.assertEqual(row[j] != col[i], (i, j) == (0, 2))

    def test_uniform_every_deletion(self):
        for k in range(1, 6):
            uniform = Counter(product(range(4), repeat=k))
            whole = Counter()
            for d in range(4):
                hist = law(k, d)
                self.assertEqual({residual(w) for w in hist}, {d})
                self.assertFalse(whole & hist)
                whole.update(hist)
                for j in range(k+1):
                    self.assertEqual(omit(hist, j), uniform)
            self.assertEqual(whole, Counter(product(range(4), repeat=k+1)))

    def test_answer_records(self):
        k = 3
        questions = [(0, 2), (2, 0), (2, 2), (1, 0)]
        encoded = []
        for d in range(4):
            records = Counter()
            for state in product(range(4), repeat=k):
                cards = sequence(state, k+1, d)
                records[tuple(answers(i, j, x, x) for (i, j), x in zip(questions, cards))] += 1
            for other in encoded:
                self.assertFalse(other & records)
                for j in range(k+1):
                    self.assertEqual(omit(records, j), omit(other, j))
            encoded.append(records)

    def test_gap_control(self):
        for k in (2, 3, 4):
            for d in range(4):
                uncoupled = {(w[-1]-w[0])%4 for w in law(k, d, False)}
                self.assertEqual(uncoupled, {d})
                self.assertEqual(Counter((w[0], w[-1]) for w in law(k, d)),
                                 Counter({p: 4**(k-2) for p in product(range(4), repeat=2)}))

    def test_order(self):
        for k in range(2, 6):
            for d in range(4):
                hist = law(k, d)
                symmetric = law(k, d, symmetric=True)
                self.assertEqual(len(hist & Counter(w[::-1] for w in hist)), 4**k//2)
                self.assertEqual(symmetric, Counter(w[::-1] for w in symmetric))
                for j in range(k+1):
                    self.assertEqual(omit(hist, j), omit(symmetric, j))
                for w in symmetric:
                    self.assertEqual(undo(w[1:], d, symmetric=True), w[:-1])

    def test_overlap_construction(self):
        from fractions import Fraction as F
        for k in range(1, 5):
            n = 4**k
            for e in range(k+1):
                size = 2**e
                m = n//size**2
                weights = Counter((g*size+i, g*size+j)
                                  for g in range(m) for i in range(size) for j in range(size))
                total = sum(weights.values())
                overlap = sum(min(F(weights[i, i], total), F(1, n)) for i in range(n))
                self.assertEqual(n*overlap**2, m)
