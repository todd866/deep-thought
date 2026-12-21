"""Boundary feedback and internal preparation in the timer permutation."""
from itertools import product
import unittest
from atlas.test_slip_duplex import PREP
from atlas.test_slip_relays import advance
from atlas.test_slip_junction import branch, faults


def trial(bits, tail, site=0):
    x = [2, *tail]
    if site:
        x[site] = 0
    z = tuple(x), 1, bits
    history, memory = [], 2
    for t in range(3*len(x)):
        x, counter, local = z
        history.append(x[-1])
        memory = (5*memory+3*x[-1]+t) % 14
        source = 2 if t < 4 else memory
        z = advance((source,)+x[1:], counter, local)
    return tuple(history)


class Feedback(unittest.TestCase):
    def test_active(self):
        for m in range(1, 7):
            tail = (2, 9, 12)*m+(5,)
            groups = {}
            for bits in product((0, 1), repeat=m):
                h = trial(bits, tail)
                self.assertEqual(groups.setdefault(faults(bits), h), h)

    def test_recover(self):
        for m in range(2, 7):
            tail = (12, 5, 9)*m+(2,)
            for bits in product((0, 1), repeat=m):
                # Obtain the total independently with a hot boundary source.
                base = branch((0,)+tail, bits, 5*m+2)
                deadline = next(t for t, p in enumerate(base) if p not in PREP)
                prefix, adaptive = [0], [0]
                for r in range(1, m):
                    stamps = [next(t for t, p in enumerate(trial(bits, tail, j))
                                   if p not in PREP) for j in (3*r-1, 3*r)]
                    prefix.append(deadline+1-3*r-sum(stamps)//2)
                    k = adaptive[-1]
                    j = 3*r if (3*r+k)%2 else 3*r-1
                    stamp = next(t for t, p in enumerate(trial(bits, tail, j)) if p not in PREP)
                    twice_delta = deadline+1-stamp-j-k
                    self.assertIn(twice_delta, (0, 2))
                    adaptive.append(k+twice_delta//2)
                self.assertEqual(adaptive, prefix)
                prefix.append(deadline-3*m-1)
                self.assertEqual(tuple(1-k%2 for k in prefix[1:]), bits)
