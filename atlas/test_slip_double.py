"""Recover a fixed layout using only endpoint events from fresh trials."""
from itertools import product
from random import Random
import unittest
from atlas.test_slip_duplex import PREP
from atlas.test_slip_relays import advance


def arrival(bits, tail, site):
    m = len(bits)
    x = [2, *tail]
    x[site] = 1 if site == 1 else 0
    state = tuple(x), 1, bits
    for t in range(5*m+2):
        x, c, b = state
        if x[-1] not in PREP:
            return t
        source = 0 if t in (0, 2*(m//2)) else 2
        state = advance((source,)+x[1:], c, b)
    raise AssertionError("no arrival")


def reconstruct(m, read):
    t = read(1)
    early = t < 4*m
    total = t+1-3*m if early else t-3*m-1-2*(m//2)
    counts = [int(early)]
    for r in range(2, m):
        k = counts[-1]
        j = 3*r if (3*r+k)%2 else 3*r-1
        counts.append(k + (3*m+total+2-read(j)-j-k)//2)
    return tuple(1-k%2 for k in [*counts, total])


class DoublePulse(unittest.TestCase):
    def test_layouts(self):
        rng = Random(42)
        for m in range(2, 9):
            for bits in product(range(2), repeat=m):
                self.check(bits, rng)
        for bits in [(0,)*100, (1,)*100, (0, 1)*50, (1, 0)*50]:
            self.check(bits, rng)

    def check(self, bits, rng):
        sites = []
        def read(j):
            sites.append(j)
            tail = rng.choices(sorted(PREP), k=3*len(bits)+1)
            return arrival(bits, tail, j)
        self.assertEqual(reconstruct(len(bits), read), bits)
        self.assertEqual(len(sites), len(bits)-1)

    def test_all_short_tails(self):
        for bits in product(range(2), repeat=2):
            for tail in product(PREP, repeat=6):
                self.assertEqual(reconstruct(2, lambda j: arrival(bits, (2,)+tail, j)), bits)
