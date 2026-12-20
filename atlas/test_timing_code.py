"""Independent finite checks in turns, with weights 2^-j."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_phase_action import bill, turns
from atlas.test_phase_slips import errors


def path(n, start, bits, t):
    angles = [turns(n, j)*t for j in range(start+1)]
    for bit in bits:
        shift = F(3 if bit else -3, 8)*min(t, 1-t)
        angles.extend(((t+shift)/3, t/3))
    return angles


class TimingCodeTest(TestCase):
    def test_read_every_word(self):
        for bits in product((False, True), repeat=5):
            for i in range(13):
                t = F(i, 12)
                angles = path(2, 4, bits, t)
                self.assertEqual(angles[:5], path(2, 4, (), t))
                links = errors(angles)
                for k, bit in enumerate(bits):
                    self.assertEqual(links.get(4+2*k) == F(1, 2),
                                     t == F(1 if bit else 2, 3))

    def test_excess_is_independent_of_word(self):
        for start in (2, 8, 16):
            for bits in product((False, True), repeat=4):
                grid = [F(i, 6) for i in range(7)]
                rows = [path(2, start, bits, t) for t in grid]
                extra = sum((bill(list(zip(grid, xs))) - turns(2, j)**2)/2**j
                            for j, xs in enumerate(zip(*rows)))
                self.assertEqual(extra, sum(F(1, 64*2**(start+2*k+1))
                                            for k in range(len(bits))))
