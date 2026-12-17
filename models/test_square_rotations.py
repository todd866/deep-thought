from cmath import exp, pi
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_rotations as rot
else:
    import square_rotations as rot


def law(xs, period, drift, ticks, scale):
    """Directly integrate rational circular cuts using equal grid cells."""
    out = Counter()
    for x, target, initial in product(xs, (0, 1), product(range(scale), repeat=period)):
        a = (1+x)/4
        assert (a*scale).denominator == 1 and (drift*scale).denominator == 1
        bits = []
        for tick in ticks:
            phase = (F(initial[tick % period], scale)+tick*drift) % 1
            hit = phase < F(1, 2) and int(phase >= a) == target
            bits.append(int(hit))
            target ^= hit
        out[tuple(bits)] += 1
    return {w: F(c, out.total()) for w,c in out.items()}


class RotationTests(unittest.TestCase):
    def test_oscillator_bank(self):
        for n in (1, 2, 5, 9):
            u = [exp(1j*(j*j+3*j)) for j in range(n)]
            c = [sum(z*exp(-2j*pi*j*k/n) for j,z in enumerate(u))/n for k in range(n)]
            self.assertAlmostEqual(sum(abs(z)**2 for z in c), 1)
            for tick in range(-2*n, 3*n):
                delta = (2**0.5-1)/n
                signal = sum(z*exp(2j*pi*(k/n+delta)*tick) for k,z in enumerate(c))
                self.assertAlmostEqual(abs(signal-u[tick%n]*exp(2j*pi*delta*tick)), 0)

    def test_circular_overlap(self):
        for x in (F(0), F(1, 2), F(3, 4)):
            for k in range(16):
                t = F(k, 16)
                p = law([x], 1, t, (0, 1), 16)
                self.assertEqual(p.get((1, 1), 0), rot.two_hits((1+x)/4, (1-x)/4, t))

    def test_recurrent_and_shifted(self):
        a, b = (F(3, 10), F(4, 10)), (F(1, 2), F(0))
        self.assertEqual(law(a, 2, F(0), range(10), 40),
                         law(b, 2, F(0), range(10), 40))
        self.assertEqual(law(a, 2, F(1, 20), (0, 2), 40),
                         law(b, 2, F(1, 20), (0, 2), 40))
        self.assertNotEqual(law(a, 2, F(1, 8), (0, 2), 40),
                            law(b, 2, F(1, 8), (0, 2), 40))

    def test_irrational_lags(self):
        for d, k in enumerate((27, 10, 273, 1002, 1282, 2815), 1):
            lo, hi = rot.lag_interval(k)
            self.assertGreater(rot.gap_bound(d, lo, hi), 0)
            self.assertEqual(rot.gap_bound(d, F(0), F(0)), 0)
