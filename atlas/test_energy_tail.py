"""Independent finite controls for scaled state trajectories and budgets."""
from cmath import exp
from fractions import Fraction
from math import tau
from unittest import TestCase

from atlas.test_clock_precision import state
from atlas.test_return_clock import evolve, rate, view


class EnergyTailTest(TestCase):
    def test_bounded_energy_and_event_error(self):
        d = 0.125
        energy = 0
        budget = 0
        for i in range(10):
            amp = 2**(-i)
            z = exp(1j*i)
            x = [amp*v for v in state(d, z)]
            energy += rate(x)-1
            worst = 0
            for m in range(8):
                y = evolve(x, m/rate(x))
                for j in range(4):
                    if (m+j) % 4:
                        base = amp*(exp(1j*tau*3*(m+j)/4)-1)
                        worst = max(worst, abs(view(y, j)-base))
            self.assertAlmostEqual(worst, 2*d*amp)
            budget += worst**2
        self.assertAlmostEqual(energy, (6+2*d**2)*4/3*(1-4**-10))
        self.assertAlmostEqual(budget, 16*d**2/3*(1-4**-10))

    def test_exact_temporal_boundary(self):
        d = Fraction(1, 4)
        for i in range(9):
            a = Fraction(1, 2**i)
            visits = 4**(i+1)
            centre = -2*a
            for sign in (-1, 1):
                signal = a*(-2 + 2*d*sign)
                self.assertEqual(visits*(signal-centre)**2, 1)
                self.assertGreater((visits+1)*(signal-centre)**2, 1)

    def test_nonzero_clock_amplitudes_shrink(self):
        for i in (0, 2, 8):
            x = [2**-i*v for v in state(0.5, 1j)]
            self.assertAlmostEqual(abs(x[1]), 2**(-i-1))
            self.assertEqual(abs(x[2])/abs(x[1]), 3)
