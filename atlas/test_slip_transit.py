"""Check constructive transit times against the full timer permutation."""
from itertools import product
import unittest
from atlas.test_slip_relays import advance
from atlas.test_slip_duplex import PREP


def trial(bits, reverse):
    n = 3*len(bits)+2
    timers = (1+int(reverse), tuple(b ^ reverse for b in bits))
    phases = (1,)+bits
    faults = 0
    target = []
    for j in range(1, n):
        if j % 3 == 2:
            faults += phases[(j+1)//3] != phases[(j+1)//3-1]
        target.append(j-faults if reverse else j+faults)
    # Build the first trajectory column by column. Each offset tunes a
    # newly reached site to phase 2 without changing the preceding sites.
    base = [2]
    horizon = target[-1]
    state = (2,)*n, *timers
    left = [2]
    for _ in range(horizon):
        state = advance(*state, inverse=reverse)
        left.append(state[0][0])
    for j, arrival in enumerate(target, 1):
        col = [0]
        for t in range(horizon):
            moving = j % 2 == (phases[(j+1)//3] ^ (t % 2))
            amount = 7 if left[t+reverse] in PREP else 1
            col.append((col[-1]+moving*(-amount if reverse else amount)) % 14)
        base.append((2-col[arrival]) % 14)
        left = [(c+base[-1]) % 14 for c in col]
    x = tuple(base), *timers
    y = (0,)+tuple(base[1:]), *timers
    seen = [None]*(n-1)
    for t in range(1, horizon+1):
        x = advance(*x, inverse=reverse)
        y = advance(*y, inverse=reverse)
        for j in range(1, n):
            if seen[j-1] is None and x[0][j] != y[0][j]:
                assert x[0][j] == 2 and y[0][j] not in PREP
                seen[j-1] = t
    return seen, target


class Transit(unittest.TestCase):
    def test_all_phase_layouts(self):
        for m in range(7):
            for bits in product((0, 1), repeat=m):
                for reverse in (False, True):
                    self.assertEqual(*trial(bits, reverse))

    def test_long_chain(self):
        bits = (0, 1)*50
        for reverse, expected in ((False, 401), (True, 201)):
            seen, target = trial(bits, reverse)
            self.assertEqual(seen, target)
            self.assertEqual(seen[-1], expected)
