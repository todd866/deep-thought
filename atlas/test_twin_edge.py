"""Exact Fraction checks for the twin-row one-extra-channel factorisation boundary."""
from fractions import Fraction as Q
from itertools import product
import unittest

def channels(m):
    tail = (Q(1),) * (m - 1)
    units = tuple(tuple(Q(1 if i == j else 0) for i in range(m + 1)) for j in range(2, m + 1))
    return ((Q(m - 1),) + (Q(1),) * m, (Q(1), Q(m - 1)) + tail,
            (Q(m - 1), Q(m - 1)) + tail) + units

def apply(cols, w):
    n = len(cols[0])
    return tuple(sum((c[i] * x for c, x in zip(cols, w)), Q(0)) for i in range(n))

def encode(m, t):
    inv, h = Q(1, m), [Q(0), Q(0), Q(0)]
    if t[0] and t[1]: h[2] = inv
    elif t[0]: h[0] = inv
    elif t[1]: h[1] = inv
    return h + [t[j] for j in range(2, m + 1)]

def owns(col, row, rows):
    return col[row] > sum((col[r] for r in rows if r != row), Q(0))

class TwinEdge(unittest.TestCase):
    def test_twin_edge(self):
        for m in range(3, 9):
            cols = channels(m)
            self.assertEqual(len(cols), m + 2)
            sel, sp = list(range(m)), (0, 1)
            for c in cols:
                self.assertEqual(len(c), m + 1)
                self.assertTrue(all(x >= Q(0) for x in c))
                self.assertFalse(owns(c, 0, sel))
                self.assertFalse(owns(c, 1, sel))
            worst = Q(0)
            for t in product((Q(0), Q(1)), repeat=m + 1):
                w = encode(m, t)
                self.assertEqual(len(w), len(cols))
                self.assertTrue(all(x >= Q(0) for x in w))
                y = apply(cols, w)
                self.assertEqual(tuple(int(v > Q(1, 2)) for v in y), t)
                worst = max(worst, max(abs(a - b) for a, b in zip(y, t)))
            self.assertEqual(worst, Q(1, m))
            for drop in range(m + 1):
                kept = [r for r in range(m + 1) if r != drop]
                spk = [r for r in sp if r in kept]
                self.assertTrue(spk)
                for r in spk:
                    self.assertFalse(any(owns(c, r, kept) for c in cols))
            tail = list(range(2, m + 1))
            self.assertTrue(all(any(owns(c, r, tail) for c in cols) for r in tail))
