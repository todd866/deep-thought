"""Check every decoder column and row with rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from unittest import TestCase


def channel(R, n, y, z):
    return (R if y == z else Q(1)) / (R+n-1)


def word_prob(R, n, word, z):
    return R**word.count(z) / (R+n-1)**len(word)


def invert(H, n, p):
    total = sum(p)
    return [((H+n-1)*v-total)/(H-1) for v in p]


class ManySigns(TestCase):
    def test_complete_decoder(self):
        for n, R, t in product(range(2, 7), (Q(2), Q(3)), range(1, 4)):
            for delta in (-Q(1, 2), Q(0), Q(1, 2)):
                H = R**t + delta
                rows = [Q(0)] * n
                valid = True
                for word in product(range(n), repeat=t):
                    p = [word_prob(R, n, word, z) for z in range(n)]
                    k = invert(H, n, p)
                    valid &= min(k) >= 0
                    for z in range(n):
                        rows[z] += k[z]
                        self.assertEqual(sum(channel(H, n, y, z)*k[y] for y in range(n)), p[z])
                self.assertEqual(rows, [Q(1)] * n)
                self.assertEqual(valid, H >= R**t, (n, R, t, H))

    def test_mixed_word_can_pass_below_threshold(self):
        k = lambda word: invert(Q(8), 3, [word_prob(Q(3), 3, word, i) for i in range(3)])
        self.assertGreaterEqual(min(k((0, 1))), 0)
        self.assertLess(min(k((0, 0))), 0)
