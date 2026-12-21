"""Enumerate physical configurations, including the otherwise unused wire cell."""
import unittest
from itertools import product
from collections import Counter
from atlas.test_slip_duplex import PREP, tap, step, read, decode


def observe(x, wire):
    w = list(wire)
    reference = []
    for _ in w.copy():
        w = w[1:]+w[:1]
        reference.append(w[0])
    assert tuple(w) == wire
    out = []
    for t in range(2*len(x)):
        x = step(x, t, True)
        w = w[1:]+w[:1]
        tap(x, w, t, False)
        out.append(w[0])
    return tuple(out), tuple(a ^ b for a, b in zip(out, reference))


class Wire(unittest.TestCase):
    def test_uniform_and_correlated(self):
        for n in range(1, 4):
            correlated = Counter()
            for x in product(PREP, repeat=n):
                clean = read(x)
                counts = Counter()
                for w in product((0, 1), repeat=2*n+1):
                    raw, restored = observe(x, w)
                    self.assertEqual(restored, clean)
                    counts[raw] += 1
                    if w[0] == 0 and w[1::2] == w[2::2]:
                        correlated[raw] += 1
                self.assertEqual(len(counts), 4**n)
                self.assertEqual(set(counts.values()), {2})
            self.assertEqual(len(correlated), 4**n)
            self.assertEqual(set(correlated.values()), {2**n})

    def test_calibration(self):
        x = PREP*5
        w = tuple(int(i%5 in (1, 3)) for i in range(2*len(x)+1))
        raw, restored = observe(x, w)
        self.assertNotEqual(decode(raw), x)
        self.assertEqual(decode(restored), x)

    def test_shared_reference(self):
        n = 2
        base = (2, 12)
        counts = Counter()
        for bits in product((0, 1), repeat=2*n):
            wire = (0,)+bits
            reference, _ = observe(base, wire)
            trials = {}
            for x in product(PREP, repeat=n):
                r, _ = observe(x, wire)
                trials[x] = r
                corrected = tuple(a ^ b ^ c for a, b, c in zip(r, reference, read(base)))
                self.assertEqual(decode(corrected), x)
            counts.update(product(trials.values(), repeat=2))
        self.assertEqual(len(counts), 4**(2*n))
        self.assertEqual(set(counts.values()), {4**n})
