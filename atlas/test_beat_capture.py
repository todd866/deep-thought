"""Numerical orbit checks plus exact adversarial interval endpoints."""
from fractions import Fraction as F
from math import sqrt
from unittest import TestCase


class Capture(TestCase):
    def test_basins(self):
        p = (sqrt(5)-1)/2
        for i in range(1001):
            x = i/1000
            for _ in range(80):
                x = 1-x*x
            self.assertAlmostEqual(x,float(i/1000>p))

    def test_traps(self):
        low,high,d = F(1,4),F(9,10),F(3,80)
        self.assertEqual(1-low**2-d,high)
        self.assertLess(1-high**2+d,low)
        self.assertLess(1-low**2-(d+F(1,100000)),high)

    def test_sensor_contact(self):
        e = F(13,160)
        self.assertEqual(F(1,8)+2*e,F(9,20)-2*e)
        for i in range(81):
            noise = F(i,1000)
            self.assertLess(F(1,8)+2*noise,F(9,20)-2*noise)

    def test_inverse(self):
        for i in range(101):
            x = i/100
            self.assertAlmostEqual(sqrt(1-(1-x*x)),x)
