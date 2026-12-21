"""Keep only changed boundary levels during the active readout."""
from collections import Counter
from itertools import product
from math import comb
import unittest
from atlas.test_slip_warm import PREP, trace


def records(n, wire):
    for x in product(PREP, repeat=n):
        levels = trace(x, wire, 2*n, 4*n)[2*n:]
        yield tuple(j for j, (a, b) in enumerate(zip(levels, levels[1:])) if a != b), tuple(
            b for a, b in zip(levels, levels[1:]) if a != b)


class Events(unittest.TestCase):
    def check_wire(self, n, wire):
        timed, bare = zip(*records(n, wire))
        self.assertEqual(len(set(timed)), 4**n)
        self.assertEqual(Counter(bare), {
            tuple(wire[-1] ^ ((j+1) % 2) for j in range(k)): comb(2*n, k)
            for k in range(2*n+1)})

    def test_every_small_wire(self):
        for n in range(1, 4):
            for wire in product((0, 1), repeat=2*n+1):
                self.check_wire(n, wire)

    def test_larger_alternating_wire(self):
        self.check_wire(6, (1, 0)*6 + (1,))
