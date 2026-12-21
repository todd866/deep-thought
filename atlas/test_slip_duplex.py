"""Exhaustive codebook checks and a prefix decoder for unseen data."""
from itertools import product
import unittest
from atlas.test_slip_cascade import obs, step

PREP = (2, 5, 9, 12)


def tap(x, w, t, fixed):
    for j, h in enumerate(obs(x)):
        if fixed:
            w[j] ^= ((j+3)*x[j] % 11) < 5
        else:
            w[j] ^= h in ((1, 6) if j%2 == t%2 else (4, 6))


def read(initial, fixed=False):
    n = len(initial)
    x, w, out = initial, [0]*(2*n+1), []
    for t in range(2*n):
        x = step(x, t, True)
        w = w[1:]+w[:1]
        tap(x, w, t, fixed)
        out.append(w[0])
    for t in reversed(range(2*n)):
        tap(x, w, t, fixed)
        w = w[-1:]+w[:-1]
        x = step(x, t, True, -1)
    assert x == initial and not any(w)
    return tuple(out)


def decode(word):
    # Future sites can be filled arbitrarily without affecting this pair.
    prefix = ()
    for j in range(0, len(word), 2):
        choices = [prefix+(p,) for p in PREP if read(prefix+(p,))[-2:] == word[j:j+2]]
        prefix, = choices
    return prefix


class Duplex(unittest.TestCase):
    def test_full_codebook(self):
        for n in range(1, 7):
            outputs = set()
            for x in product(PREP, repeat=n):
                outputs.add(read(x))
                fixed = read(x, fixed=True)
                for t in range(n, 2*n):
                    if t%2:
                        self.assertEqual(fixed[t-1], fixed[t])
            self.assertEqual(len(outputs), 4**n)

    def test_decode(self):
        for x in product(PREP, repeat=3):
            self.assertEqual(decode(read(x)), x)
        x = (5, 9, 2, 12, 9)*6
        self.assertEqual(decode(read(x)), x)
