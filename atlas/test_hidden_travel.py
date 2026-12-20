"""Exact arithmetic controls for unwrapped fastest-mode travel, in turns."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_phase_slips import cut, errors, ramp, route


def allowance(n):
    return F(2, 2**n)


def work_in_turns(n):
    return F(4**n, 3)


class HiddenTravelTest(TestCase):
    def test_winding_choices(self):
        for n in (0, 1, 3, 12, 100):
            # Avoiding opposition on the first n links fixes these ratios.
            candidates = [abs(4**n*(w+F(1, 3))) for w in range(-20, 21)]
            self.assertEqual(min(candidates), work_in_turns(n))
            self.assertEqual(work_in_turns(n)*allowance(n)**2, F(4, 3))

    def test_peak_and_variation_of_serial_route(self):
        for n in (0, 1, 6, 24):
            t = (cut(n+1)+cut(n+2))/2
            self.assertEqual(errors(route(n, t, n+4)), {n: F(1, 2)})
            partition = sorted({F(i, 17) for i in range(18)} | {t, F(1, 2)})
            angles = [ramp(0, u)*work_in_turns(n) for u in partition]
            variation = sum(abs(a-b) for a, b in zip(angles, angles[1:]))
            self.assertEqual(variation, work_in_turns(n))
            self.assertEqual(angles[-1] % 1, F(1, 3))

    def test_threshold_endpoints(self):
        for n in range(10):
            for b in (allowance(n), allowance(n)-F(1, 2**(n+10)), allowance(n+1)):
                depth = next(j for j in range(n+2) if allowance(j) <= b)
                factor = 1 if b == allowance(n) else 4
                self.assertEqual(work_in_turns(depth), factor*work_in_turns(n))
