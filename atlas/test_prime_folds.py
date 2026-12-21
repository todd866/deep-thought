"""Independent partition, orbit and reflection checks."""
from itertools import product
from math import gcd, lcm
import unittest


def partitions(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
        return
    for x in range(max(prefix)+2):
        yield from partitions(n, prefix+(x,))


def axes(w):
    return {a for a in range(len(w))
            if all(w[(a-i) % len(w)] == c for i, c in enumerate(w))}


class PrimeFolds(unittest.TestCase):
    def test_autonomous_partitions(self):
        for n in range(1, 10):
            found = []
            for p in partitions(n):
                if len(set(zip(p, p[1:]+p[:1]))) == len(set(p)):
                    found.append(p)
            self.assertCountEqual(found, [tuple(i % d for i in range(n))
                                         for d in range(1, n+1) if n % d == 0])

    def test_independent_offsets(self):
        for a, b in product(range(1, 25), repeat=2):
            pairs = {(i, j) for i in range(a) for j in range(b)}
            count = 0
            while pairs:
                x, y = next(iter(pairs))
                orbit = {((x+t) % a, (y+t) % b) for t in range(lcm(a,b))}
                self.assertEqual(len(orbit), lcm(a,b))
                self.assertLessEqual(orbit, pairs)
                pairs -= orbit
                count += 1
            self.assertEqual(count, gcd(a,b))

    def test_reflections(self):
        for n in range(1, 7):
            for w in product("ABC", repeat=n):
                a = axes(w)
                for k in (2, 3):
                    self.assertEqual(axes(w*k), {i+n*j for i in a for j in range(k)})
                # Enumerate every possible image of phase zero under reversal.
                for x in range(n):
                    rev = [(x-i) % n for i in range(n)]
                    self.assertEqual(x in a, all(w[rev[i]] == w[i] for i in range(n)))
                    self.assertTrue(all((x+1-rev[i]) % n == (i+1) % n for i in range(n)))
        self.assertTrue(axes("AAB"))
        self.assertFalse(axes("ABC"))
