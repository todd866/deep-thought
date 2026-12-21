"""Compare shifted snapshots to a second, synchronised full simulation."""
from itertools import product
import random
import unittest
from atlas.test_slip_relays import advance


class Reslice(unittest.TestCase):
    def check(self, bits, reverse, x):
        n = len(x)
        offsets = [0, 0]
        previous, delay = 1, 0
        for bit in bits:
            delay += bit != previous
            offsets.extend([(-delay if reverse else delay)]*3)
            previous = bit
        z = x, 1+reverse, tuple(b ^ reverse for b in bits)
        states = [z]
        for _ in range(5*n):
            states.append(advance(*states[-1], inverse=reverse))

        def slice_at(t):
            return tuple(states[t+off][0][i] for i, off in enumerate(offsets))

        t0 = len(bits)
        counter = states[t0][1]
        y = slice_at(t0), counter, (counter % 2,)*len(bits)
        for t in range(t0+1, len(states)-len(bits)):
            y = advance(*y, inverse=reverse)
            self.assertEqual(y[0], slice_at(t))

    def test_patterns(self):
        rng = random.Random(8523)
        for m in range(7):
            for bits in product((0, 1), repeat=m):
                for reverse in (False, True):
                    self.check(bits, reverse, tuple(rng.randrange(14) for _ in range(3*m+2)))

    def test_alternating(self):
        rng = random.Random(993)
        for reverse in (False, True):
            self.check((0, 1)*50, reverse, tuple(rng.randrange(14) for _ in range(302)))
