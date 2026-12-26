"""Exact finite laws for a stationary clock with a rare extra tick."""
from collections import defaultdict
from fractions import Fraction as F
import unittest

MARK = '1011100010'
WORDS = tuple(s+MARK for s in ('0', '1', '01'))


def law(n, p):
    result = defaultdict(F)
    probs = ((1-p)/2, (1-p)/2, p)

    def extend(bits, mass):
        if len(bits) >= n:
            result[bits[:n]] += mass
        else:
            for w, q in zip(WORDS, probs):
                if q:
                    extend(bits+w, mass*q)

    for w, q in zip(WORDS, probs):
        if q:
            for pos in range(len(w)):
                extend(w[pos:], q/(11+p))
    return result


class Slip(unittest.TestCase):
    def test_stationary(self):
        p = F(1, 7)
        dist = law(24, p)
        self.assertEqual(sum(dist.values()), 1)
        for i in (0, 1):
            marginal = defaultdict(F)
            for w, prob in dist.items():
                marginal[w[i:i+23]] += prob
            self.assertEqual(marginal, law(23, p))

    def test_decoder(self):
        support = law(11, F(1, 3))
        self.assertEqual(len(support), 30)
        damaged = set(support)
        for w in support:
            for i in range(11):
                damaged.add(w[:i]+str(1-int(w[i]))+w[i+1:])
        self.assertTrue(damaged.isdisjoint(w[::-1] for w in damaged))
        short = law(10, F(1, 3))
        self.assertTrue(any(sum(x != y for x, y in zip(a, b[::-1])) <= 2
                            for a in short for b in short))

    def test_finite_record(self):
        for p in (F(1, 1000), F(1, 5)):
            for n in (1, 10, 11, 12, 22, 33, 44, 55):
                old, new = law(n, F(0)), law(n, p)
                tv = sum(q-new.get(w, 0) for w, q in old.items()
                         if q > new.get(w, 0))
                k = (n+9)//11
                self.assertLessEqual(tv, 1-11*(1-p)**(k+1)/(11+p))
                if n >= 22:
                    self.assertEqual(sum(q for w, q in new.items()
                                         if w[:10] == w[12:22] == MARK), p/(11+p))
                    self.assertGreaterEqual(tv, p/(11+p))


if __name__ == '__main__':
    unittest.main()
