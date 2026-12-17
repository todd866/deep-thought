from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_precision_floor as floor, square_short as short
else:
    import square_precision_floor as floor, square_short as short


def transcript(n, l, r, dl, dr):
    """Differentiate all recorded path probabilities for each known start."""
    mass = (1+l, 1-l, 1+r, 1-r)
    slopes = (dl, -dl, dr, -dr)
    total = F(0)
    for start in range(4):
        for word in product((0, 1), repeat=n):
            target, p, dp = start, F(1), F(0)
            for bit in word:
                q, dq = F(mass[target], 4), F(slopes[target], 4)
                if not bit:
                    q, dq = 1-q, -dq
                p, dp = p*q, dp*q+p*dq
                target = short.update(target, bit)
            total += dp*dp/p
    return total/(4*n)


class ShortTests(unittest.TestCase):
    def test_all_two_trial_trees(self):
        self.assertEqual(short.two_trial_bound(), F(5, 16))

    def test_paths(self):
        for n in range(1, 6):
            for l, r in ((F(0), F(0)), (F(-3, 5), F(7, 8)), (F(999, 1000), F(-1, 4))):
                a, _, c = floor.information(l, r, floor.FULL)
                for u, v in ((1, 0), (0, 1), (1, -1)):
                    expect = (a*u*u*short.switch_fraction(n, l)
                              + c*v*v*short.switch_fraction(n, r))
                    self.assertEqual(transcript(n, l, r, u, v), expect)

    def test_three_trial_mixture(self):
        for l, r in product([F(i, 8) for i in range(-7, 8)], repeat=2):
            a, b, c = floor.information(l, r, floor.MIDDLE)
            left, _, right = floor.information(l, r, floor.FULL)
            def excess(x, full, mixed):
                return (27*short.switch_fraction(3, x)-F(19, 2))*full+mixed
            p, q = excess(l, left, a), excess(r, right, c)
            self.assertGreaterEqual(min(p, q), 0)
            self.assertGreaterEqual(p*q, b*b)
