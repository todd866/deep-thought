"""Identical prepared arms of a passive common-source comparator."""
from itertools import product
import random
import unittest
from atlas.test_slip_relays import advance
from atlas.test_slip_duplex import PREP


def branch(x, bits, steps):
    state = x, 1, bits
    history = []
    for _ in range(steps):
        history.append(state[0][-1])
        state = advance(*state)
    return history


def faults(bits):
    return sum(a != b for a, b in zip((1,)+bits, bits))


class Junction(unittest.TestCase):
    def check(self, x, layouts):
        d = len(x)-1
        length = 6*len(x)
        base = branch(x, (1,)*len(layouts[0]), length)
        groups, phases = {}, {}
        for bits in layouts:
            k = faults(bits)
            raw = branch(x, bits, length)
            self.assertTrue(all((a-b) % 7 == 0 for a, b in zip(base, raw[k:])))
            self.assertEqual(phases.setdefault(k, raw), raw)
            detector = tuple(a in PREP for a in raw)
            self.assertEqual(detector.index(False), d+k)
            self.assertEqual(groups.setdefault(detector, k), k)
        self.assertEqual(len(groups), len(set(map(faults, layouts))))

    def test_all_small_preparations(self):
        for tail in product(PREP, repeat=4):
            self.check((0,)+tail, [(1,), (0,)])

    def test_patterns(self):
        rng = random.Random(58)
        for m in range(2, 9):
            layouts = list(product((0, 1), repeat=m))
            for _ in range(3):
                self.check((0,)+tuple(rng.choice(PREP) for _ in range(3*m+1)), layouts)

    def test_same_terminal_phase(self):
        x = (0,)+(2,)*301
        self.check(x, [(1,)*100, (0, 1)*50, (0, 1)+(1,)*98, (1,)*98+(0, 1)])
