"""Finite controls for clock ambiguity and the resonant comparison."""
from math import sqrt, tau
from cmath import exp
from unittest import TestCase


class ReferenceClock(TestCase):
    def test_increasing_horizon(self):
        # Odd return times yielding close clock phases for opposite inputs.
        previous = 3
        for k in (1,5,29,169,985,5741):
            self.assertEqual((-1)*(-1)**k,1)
            gap = abs(exp(1j*tau*sqrt(2)*k)-1)
            self.assertGreater(gap,0)
            self.assertLess(gap,previous)
            previous = gap
        self.assertLess(previous,0.001)

    def test_parity_control(self):
        for period in range(1,20):
            classes = [{(-1)**k for k in range(2*period) if k%period == j}
                       for j in range(period)]
            self.assertEqual(all(len(c)==1 for c in classes),period%2 == 0)

    def test_matched_reference(self):
        for m in range(1,9):
            for k in range(2*m):
                c = exp(1j*tau*k/(2*m))
                for z in (1,-1,1j,exp(0.43j)):
                    self.assertAlmostEqual(z*(-1)**k/c**m,z)
