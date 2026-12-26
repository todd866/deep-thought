"""Sparse sample schedule on one trajectory. Zero-based half-open time."""
from itertools import product
from math import isqrt
from fractions import Fraction as F
import unittest


def schedule(p, b, k, c):
    end = p+c
    cap = end-k
    assert 0 < c <= k <= end and b > 0
    spans = [(0, min(b+k, end)), (cap, end)]
    spans.extend((t, t+k) for t in range(b, cap+1, b))
    return spans


def comparisons(p, b, k, c):
    cap = p+c-k
    for d in range(1, p+1):
        t = min(cap, (d//b+1)*b) if d <= cap else d
        yield t-d, t, min(k, p+c-t)


class Sparse(unittest.TestCase):
    def test_coverage(self):
        for p in range(1, 70):
            for k in (1, 4, 9, 16):
                for c in {1, k, max(1, k//2)}:
                    if k > p+c:
                        continue
                    b = isqrt(p*k)+1
                    used = {i for lo, hi in schedule(p, b, k, c) for i in range(lo, hi)}
                    self.assertLess(max(used), p+c)
                    for d, (x, y, n) in enumerate(comparisons(p, b, k, c), 1):
                        self.assertEqual((y-x, n), (d, min(k, p+c-d)))
                        self.assertTrue(all(x+i in used and y+i in used for i in range(n)))

    def test_all_loops(self):
        for d in range(1, 13):
            a, t, n = list(comparisons(12, 5, 8, 3))[d-1]
            for s in product((0, 1), repeat=d):
                self.assertTrue(all(s[(a+i)%d] == s[(t+i)%d] for i in range(n)))

    def test_completion(self):
        for pattern in product((0, 1, None), repeat=8):
            for d in range(4, 8):
                conflict = any(x is not None and y is not None and x != y
                               for x, y in zip(pattern, pattern[d:]))
                if not conflict:
                    bits = {i%d: x for i, x in enumerate(pattern) if x is not None}
                    self.assertTrue(all(x is None or bits[i%d] == x
                                        for i, x in enumerate(pattern)))

    def test_example(self):
        p, b, k = 2**100, 2**55, 1332
        self.assertLess(b+k+(p//b+1)*k, 10**17)
        self.assertEqual(F(p, 2**(k//12-1))+F(24, 2**12), F(7, 1024))


if __name__ == '__main__':
    unittest.main()
