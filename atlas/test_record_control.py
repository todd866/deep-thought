"""Count hidden states before and after reversible preparation."""
from collections import Counter
from itertools import product
from math import log2
import unittest

from atlas.test_record_blank import device


def control(x, b):
    r, c, j, a = x
    if r != c and j < b:
        return r, c, a, j
    return x


def divergence(weights, width):
    total = sum(weights.values())
    return sum(w / total * log2(width * w / total) for w in weights.values())


class RecordControl(unittest.TestCase):
    def test_full_exchange(self):
        for m, length in product((2, 3, 4), (1, 2, 3, 8)):
            f, _ = device(m, length, False)
            for b in range(1, length+1):
                states = {x + (a,) for x in f for a in range(b)}
                self.assertEqual({control(x, b) for x in states}, states)
                for x in states:
                    self.assertEqual(control(control(x, b), b), x)
                projected = Counter(control(x+(0,), b)[:3] for x in f)
                self.assertEqual(max(projected.values()), b)
                active = {x for x in f if x[0] != x[1] and
                          all(z == x[0] for z in self.future(f, x, length))}
                self.assertEqual(active, {x for x in f if x[0] != x[1] and x[2] == 0})

    @staticmethod
    def future(f, x, length):
        for _ in range(length):
            x = f[x]
            yield x[1]

    def test_hidden_balance(self):
        for m, length in product((2, 3, 4), (1, 3, 16, 1024)):
            f, informed = device(m, length, False)
            for b in {1, max(1, length//2), length}:
                initial = [x+(0,) for x in f if x[2] < b]
                full = Counter(control(x, b) for x in initial)
                self.assertEqual(len(full), len(initial))
                net = Counter()
                for (r, c, j, a), w in full.items():
                    self.assertIn((r, c, j), informed)
                    net[r, c, j] += w
                if b == length:
                    self.assertEqual(net, informed)
                joint = divergence(full, len(f)*b)
                visible = divergence(net, len(f))
                self.assertAlmostEqual(joint, log2(m*length))
                self.assertAlmostEqual(joint-visible, log2(b)/m)
                self.assertAlmostEqual(log2(len(f)/len(initial))+log2(b), joint)
