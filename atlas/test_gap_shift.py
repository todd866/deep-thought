"""Integer coordinates at scale s per unit. Each read reduces scale by four."""
from collections import Counter
from itertools import product
import unittest


def split(u, s):
    for i in range(3):
        lo = (1+11*i)*s
        if u < lo:
            return 3, u-8*i*s
        if u < lo+8*s:
            return i, u-lo
    return 3, u-24*s


def pack(i, x, s):
    if i < 3:
        return x+(1+11*i)*s
    return x+8*s*sum(x >= k*s for k in (1, 4, 7))


class Shift(unittest.TestCase):
    def test_both_inverses(self):
        for s in (4, 12, 64):
            for u in range(32*s):
                i, x = split(u, s)
                self.assertTrue(0 <= x < 8*s)
                self.assertEqual(pack(i, x, s), u)
            for i, x in product(range(4), range(8*s)):
                self.assertEqual(split(pack(i, x, s), s), (i, x))

    def test_first_distinction(self):
        # Three gap flags depend on at most three successive symbols per stack.
        # Use exact cylinder weights. A non-gap transfer moves a symbol to x.
        outcomes = []
        for swap in (True, False):
            counts = Counter()
            for pair in product(range(4), repeat=6):
                left, right = list(pair[:3]), list(pair[3:])
                flags = []
                for _ in range(3):
                    flags.append(right[0] == 3)
                    if flags[-1] and swap:
                        left, right = right, left
                    else:
                        left.insert(0, right.pop(0))
                counts[tuple(flags)] += 1
            outcomes.append(counts)
        for pattern in product((False, True), repeat=2):
            self.assertEqual(*[sum(c[pattern+(b,)] for b in (False, True)) for c in outcomes])
        self.assertEqual([c[(True,)*3] for c in outcomes], [256, 64])

    def test_words(self):
        n = 6
        words = Counter()
        gap = Counter()
        for y in range(32*4**n):
            u, s, word = y, 4**n, []
            for _ in range(n):
                i, u = split(u, s)
                word.append(i)
                s //= 4
            words[tuple(word)] += 1
            gap[tuple(i == 3 for i in word)] += 1
        self.assertEqual(len(words), 4**n)
        self.assertEqual(set(words.values()), {32})
        for bits in product((False, True), repeat=n):
            self.assertEqual(gap[bits], 32*3**bits.count(False))


if __name__ == '__main__':
    unittest.main()
