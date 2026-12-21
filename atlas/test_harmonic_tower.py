"""Compare measured circular separation to the exact harmonic classification."""
import itertools
import math
import unittest


def compare(q, d):
    n = q**d
    signatures = []
    for h in range(n):
        mask = sum(1 << (k-1) for k in range(1, n)
                   if n//q <= k*h % n <= n-n//q)
        level = next((1 << i for i in range(d)
                      if h % (q**i) == 0 and math.gcd(h//q**i, q) == 1), 0)
        signatures.append((mask, level))
    success = 0
    for taps in itertools.product(range(n), repeat=d):
        seen = levels = 0
        for h in taps:
            offsets, layer = signatures[h]
            seen |= offsets
            levels |= layer
        works = seen == (1 << (n-1))-1
        if works != (levels == (1 << d)-1):
            raise AssertionError((q, d, taps))
        success += works
    return success


class TestTower(unittest.TestCase):
    def test_all_orders(self):
        for q, d in [(2, 4), (3, 3), (4, 3), (6, 2)]:
            units = sum(math.gcd(i, q) == 1 for i in range(q))
            self.assertEqual(compare(q, d),
                             math.factorial(d)*units**d*q**(d*(d-1)//2))

    def test_composite(self):
        # Both orders 2 and 5 are nonzero modulo 6, but 2 loses a distinction.
        self.assertEqual([2*18 % 36, 6*18 % 36], [0, 0])
        for k in range(1, 36):
            self.assertTrue(any(6 <= a*k % 36 <= 30 for a in (5, 6)))
