"""Finite record multiplicity and the first hidden return."""
from collections import Counter
from itertools import product
import unittest

from atlas.test_age_mirror import involutions
from atlas.test_auto_mirror import variants
from atlas.test_finite_rigidity import observe


class MemoryPacking(unittest.TestCase):
    def test_all_starts(self):
        for size in range(1, 6):
            states = range(size)
            maps = list(involutions(tuple(states)))
            for j, k in product(maps, repeat=2):
                tick = [j[k[z]] for z in states]
                for emit in product("AB", repeat=size):
                    if any(emit[k[z]] != emit[z] for z in states):
                        continue
                    streams = [observe(tick, emit, z, 20)[0] for z in states]
                    for m in range(1, 5):
                        counts = Counter(s[:m] for s in streams if s[:m]*2 == s[:2*m])
                        for w, copies in counts.items():
                            self.assertLessEqual(len(variants(w))*copies, size)
                        for z, s in enumerate(streams):
                            w = s[:m]
                            if s[:3*m] != w*3:
                                continue
                            for k0 in range(2, 5):
                                if k0*len(variants(w)) <= size or s[:(k0+1)*m] != w*(k0+1):
                                    continue
                                self.assertTrue(any(observe(tick, emit, z, q*m)[1] == z
                                                    for q in range(1, k0)))

    def test_two_copies_can_mislead(self):
        emit = "ABAAB"
        k = [(-x) % 5 for x in range(5)]
        j = [(1-x) % 5 for x in range(5)]
        tick = [j[k[x]] for x in range(5)]
        self.assertTrue(all(emit[x] == emit[k[x]] for x in range(5)))
        self.assertEqual(len(variants("ABA")), 3)
        self.assertEqual(observe(tick, emit, 0, 3), ("ABA", 3))
        self.assertEqual(observe(tick, emit, 0, 7), ("ABAABAB", 2))

    def test_saturated_clock(self):
        for k in range(1, 50):
            states = list(product((0, 1), range(k)))
            j = {(b, i): (1-b, -i % k) for b, i in states}
            mid = {(b, i): (b, (-i-(1-b)) % k) for b, i in states}
            for x in states:
                self.assertEqual(j[j[x]], x)
                self.assertEqual(mid[mid[x]], x)
            z = (0, 0)
            for t in range(4*k+1):
                self.assertEqual(z, (t % 2, ((t+1)//2) % k))
                z = j[mid[z]]
