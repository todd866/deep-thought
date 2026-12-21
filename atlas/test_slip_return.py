"""Enumerate every prepared state and reverse the complete ring of return bits."""
from itertools import product
from collections import Counter
import unittest
from atlas.test_slip_cascade import obs, step


def add_taps(x, wire):
    return tuple(w ^ (h in (1, 6)) for h, w in zip(obs(x), wire)) + wire[len(x):]


def read(x):
    n = len(x)
    wire = (0,)*(2*n+1)
    output = []
    initial = x, wire
    for t in range(2*n):
        x = step(x, t, True)
        wire = add_taps(x, wire[1:]+wire[:1])
        output.append(wire[0])
    for t in reversed(range(2*n)):
        wire = add_taps(x, wire)
        wire = wire[-1:]+wire[:-1]
        x = step(x, t, True, -1)
    assert (x, wire) == initial
    return tuple(output)


class Return(unittest.TestCase):
    def test_all_preparations(self):
        for n in range(1, 7):
            pairs = set()
            counts = Counter()
            for x in product((2, 5, 9, 12), repeat=n):
                b = tuple(p in (5, 12) for p in x)
                y = read(x)
                self.assertEqual(y[::2], y[1::2])
                pairs.add((b, y))
                counts[y] += 1
            self.assertEqual(len(counts), 2**n)
            self.assertEqual(set(counts.values()), {2**n})
            for k in range(2*n+1):
                m = (k+1)//2
                links = {(b[:m], y[:k]) for b, y in pairs}
                self.assertEqual(len(links), 2**m)
                self.assertEqual(len({z for _, z in links}), 2**m)

    def test_round_trip(self):
        x = (2, 5, 9, 12)*25
        y = read(x)
        self.assertEqual(y[::2], y[1::2])
        for j in (0, 1, 37, 98, 99):
            z = read(x[:j]+(14-x[j],)+x[j+1:])
            self.assertEqual(y[:2*j], z[:2*j])
            self.assertNotEqual(y[2*j], z[2*j])
            self.assertNotEqual(y[2*j+1], z[2*j+1])
