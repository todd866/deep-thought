"""Exact checks of independent starts on one shared random loop."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

WORDS = ('01011100010', '011011100010')


def check_law(m, n, r):
    h = 1+(n+9)//11
    ref = Counter()
    for t in product(WORDS, repeat=h):
        s = ''.join(t)
        for i in range(len(t[0])):
            ref[s[i:i+n]] += 1
    good = Counter()
    total = 0
    for words in product(WORDS, repeat=m):
        s = ''.join(words)
        total += len(s)**r
        groups = []
        for j, word in enumerate(words):
            block = ''.join((words+words)[j:j+h])
            groups.append([block[i:i+n] for i in range(len(word))])
        for starts in product(range(m), repeat=r):
            used = {(j+t) % m for j in starts for t in range(h)}
            if len(used) == r*h:
                good.update(product(*(groups[j] for j in starts)))
    return ref, good, total, h


class Resample(unittest.TestCase):
    def test_conditional_law(self):
        for m, n, r in [(4, 1, 3), (5, 12, 2), (6, 13, 2)]:
            ref, good, total, h = check_law(m, n, r)
            count = sum(good.values())
            self.assertGreater(count, 0)
            self.assertEqual(len(good), len(ref)**r)
            for clips, mass in good.items():
                probability = F(1)
                for c in clips:
                    probability *= F(ref[c], sum(ref.values()))
                self.assertEqual(F(mass, count), probability)
            self.assertLessEqual(F(total-count, total), F(r*(r-1)*6*(2*h-1), 11*m))

    def test_overlap(self):
        for k in range(1, 9):
            s = '01001110110110001'
            clips = [(s*2)[i:i+2*k] for i in range(len(s))]
            for i, a in enumerate(clips):
                for j, b in enumerate(clips):
                    if i//k == j//k:
                        self.assertTrue(any(a[d:d+k] == b[:k] or b[d:d+k] == a[:k]
                                            for d in range(k)))

    def test_numbers(self):
        p, k = 2**100, 1536
        h = 1+(2*k+9)//11
        self.assertLess(F(2**41*(2**41-1)*6*(2*h-1), 11*(p//12)), F(15,1000))
        self.assertGreater(F(2**47*(2**47-1), 2*((p+k-1)//k)), 11)
        self.assertLess(F(2**47*(2**47-1)*k, 2**127), F(1,10**6))


if __name__ == '__main__':
    unittest.main()
