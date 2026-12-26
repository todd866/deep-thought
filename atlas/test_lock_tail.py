"""Exact stationary lock laws with finite residual state and arbitrarily long tails."""
from fractions import Fraction as F
from collections import defaultdict
import unittest


def tail(j):
    return F(2, (j+1)*(j+2))


def capped(m):
    return {**{j: tail(j)-tail(j+1) for j in range(m)}, 2*m+1: tail(m)}


def law(m, n):
    # At residual zero output a miss and draw the next run length.
    dist = capped(m)
    states = {('', j): sum(w for length, w in dist.items() if length >= j)/2
              for j in range(2*m+2)}
    for _ in range(n):
        nxt = defaultdict(F)
        for (word, j), mass in states.items():
            if j:
                nxt[word+'1', j-1] += mass
            else:
                for length, w in dist.items():
                    nxt[word+'0', length] += mass*w
        states = nxt
    result = defaultdict(F)
    for (word, j), mass in states.items():
        result[word] += mass
    return result


class LockTail(unittest.TestCase):
    def test_moments(self):
        for m in range(1, 81):
            d = capped(m)
            self.assertEqual(sum(d.values()), 1)
            self.assertEqual(sum(j*p for j, p in d.items()), 1)
            self.assertEqual(sum(p for j, p in d.items() if j), F(1, 3))
            for n in range(m+1):
                self.assertEqual(sum(max(j-n, 0)*p for j, p in d.items())/2, F(1,n+2))

    def test_all_records(self):
        for m in range(1, 7):
            self.assertEqual(law(m, m+1), law(m+1, m+1))
            self.assertNotEqual(law(m, m+2), law(m+1, m+2))

    def test_telescoping(self):
        for m in range(1, 6):
            dist = law(m, 8)
            self.assertEqual(sum(dist.values()), 1)
            for n in range(1, 8):
                entry_sum = sum(p for w, p in dist.items() for j in range(1, n+1)
                                if w.startswith('0'+'1'*j))
                rest = sum(p for w, p in dist.items() if w.startswith('1'*(n+1)))
                self.assertEqual(entry_sum+rest, F(1, 2))


if __name__ == '__main__':
    unittest.main()
