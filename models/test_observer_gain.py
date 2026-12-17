"""Controls for fixed gain, bounded-error sine detection."""
from fractions import Fraction as F
from itertools import product
from math import cos, pi, sqrt
import unittest


def align(targets, base):
    """Targets are phases in full turns. Set digits least significant first."""
    j = 0
    for i, target in enumerate(targets):
        digit = round(base * target - F(j, base**i)) % base
        j += digit * base**i
    return j


class Gain(unittest.TestCase):
    def test_three(self):
        # Include half-step ties and endpoints of the phase circle.
        for target in product([F(i, 16) for i in range(16)], repeat=3):
            j = align(target, 8)
            self.assertTrue(0 <= j < 512)
            for i, phase in enumerate(target):
                turns = (1 + F(1, 8**(i+1))) * j
                error = (turns - phase + F(1, 2)) % 1 - F(1, 2)
                self.assertLessEqual(abs(error), F(1, 16))
        self.assertGreater(cos(pi/8) / sqrt(3), 0.5)

    def test_four_equal_gains(self):
        # A single active mode is enough to hit the ambiguity boundary.
        for j in range(257):
            clean = cos(2*pi*j/256) / 2
            self.assertLessEqual(abs(clean/2), 0.25)
            self.assertLessEqual(abs(clean/2 - clean), 0.25)

    def test_square_summable_tail(self):
        # g_i = 2^(-i-1). The worst finite mixture is proportional to g.
        for count in (1, 4, 32, 128):
            power = sum(F(1, 4**(i+1)) for i in range(2, 2+count))
            self.assertLess(power, F(1, 48))
            self.assertLess(power, F(1, 4)**2)


if __name__ == "__main__":
    unittest.main()
