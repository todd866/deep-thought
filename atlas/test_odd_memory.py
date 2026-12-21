"""Check orbit collisions, phase reconstruction and a finite-time boundary."""
from itertools import product
import unittest


class OddMemory(unittest.TestCase):
    def test_all_small_transducers(self):
        # Equal joint states have identical entire futures. Any phase
        # recoverable after warm-up must divide the eventual cycle length.
        for size in range(1, 5):
            for actions in product(range(size), repeat=2*size):
                for word in ((0,), (0, 0, 1), (0, 1, 1, 0, 1)):
                    seen = {}
                    i = y = 0
                    while (i % len(word), y) not in seen:
                        seen[i % len(word), y] = i
                        y = actions[word[i % len(word)]*size+y]
                        i += 1
                    period = i - seen[i % len(word), y]
                    self.assertLessEqual(period & -period, size)

    def test_attainment(self):
        for m in range(1, 201):
            states = m & -m
            odd = m // states
            phases = {}
            for i in range(3*m):
                key = i % odd, i % states
                self.assertEqual(phases.setdefault(key, i % m), i % m)
            self.assertEqual(len(phases), m)

    def test_fixed_windows_can_hide_parity(self):
        # v3(t+1) has unbounded values. Equal finite prefixes at opposite
        # parities coexist with distinct infinite tails.
        def valuation(x):
            v = 0
            while x % 3 == 0:
                v += 1
                x //= 3
            return v

        for k in range(1, 9):
            p = 3**k
            self.assertTrue(all(valuation(i) == valuation(i+p) for i in range(1, p)))
            self.assertNotEqual(valuation(2*p), valuation(3*p))
            self.assertEqual(p % 2, 1)
