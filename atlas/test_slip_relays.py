"""Distributed toggles with a boundary pulse counter."""
from itertools import product
import random
import unittest
from atlas.test_slip_duplex import PREP, step


def advance(x, counter, bits, inverse=False):
    n = len(x)
    if inverse:
        counter = (counter-1) % (2*n)
        bits = tuple(1-b for b in bits)
    y = list(x)
    for i in range(n):
        t = counter if i < 2 else bits[(i-2)//3]
        if i % 2 == t % 2:
            live = t == 0 if i == 0 else (y if inverse else x)[i-1] not in PREP
            y[i] = (x[i]+(-1 if inverse else 1)*(1 if live else 7)) % 14
    if not inverse:
        counter = (counter+1) % (2*n)
        bits = tuple(1-b for b in bits)
    return tuple(y), counter, bits


class Relays(unittest.TestCase):
    def test_synced(self):
        for m in range(2):
            n = 3*m+2
            for x in product(PREP, repeat=n):
                z = x, 0, (0,)*m
                for t in range(2*n):
                    z = advance(*z)
                    x = step(x, t, True)
                    self.assertEqual(z[0], x)
                self.assertEqual(z[1:], (0, (0,)*m))

    def test_scrambled(self):
        rng = random.Random(219)
        for m in range(1, 34):
            n = 3*m+2
            for _ in range(30):
                z = tuple(rng.randrange(14) for _ in range(n)), rng.randrange(2*n), tuple(
                    rng.randrange(2) for _ in range(m))
                self.assertEqual(advance(*advance(*z), inverse=True), z)
                self.assertEqual(advance(*advance(*z, inverse=True)), z)
