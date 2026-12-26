"""Exact word frequencies on aligned cells of the actual four-branch map."""
from collections import Counter
from itertools import product
import unittest


def flags(u, n):
    s = 4**n
    for _ in range(n):
        ordinary = False
        for lo in (1, 12, 23):
            if lo*s <= u < (lo+8)*s:
                u -= lo*s
                ordinary = True
                break
        if not ordinary:
            u -= 8*s*sum(u >= k*s for k in (9, 20, 31))
        yield not ordinary
        s //= 4


class Prediction(unittest.TestCase):
    def test_laws(self):
        for n in range(1, 7):
            counts = Counter(tuple(flags(i, n)) for i in range(32*4**n))
            self.assertEqual(len(counts), 2**n)
            for w, mass in counts.items():
                self.assertEqual(mass, counts[w[::-1]])
                self.assertEqual(mass, 32*3**w.count(False))
            for w in product((True, False), repeat=n-1):
                self.assertEqual(counts[w+(False,)], 3*counts[w+(True,)])


if __name__ == '__main__':
    unittest.main()
