"""Numerically integrate the coupled equations independently of the orbit formula."""
from math import atan, exp, sin, sqrt
import unittest


def rhs(state):
    a, b, v, w = state
    exchange = sin(b-a)/2
    return v, w, exchange-sin(a), -exchange-sin(b)


def advance(state, dt):
    def stage(slope, step):
        return tuple(x+step*y for x, y in zip(state, slope))
    p = rhs(state)
    q = rhs(stage(p, dt/2))
    r = rhs(stage(q, dt/2))
    s = rhs(stage(r, dt))
    return stage([(a+2*b+2*c+d)/6 for a, b, c, d in zip(p,q,r,s)], dt)


def distance(state):
    a, b, v, w = state
    return 4*sin((a-b)/2)**2+(v-w)**2


class TwinWindow(unittest.TestCase):
    def test_exact_and_perturbed(self):
        # E=4, T=4, H=6. Perturb both positions and speeds asymmetrically.
        radius = sqrt(4/(8*exp(18)))
        for sign in (0, -1, 1):
            d = sign*radius/4
            x = d, -2*d, 2+d, -2+2*d
            self.assertGreater(distance(x), 4)
            for step in range(1, 1201):
                x = advance(x, 0.005)
                if step >= 800:
                    self.assertLess(distance(x), 4)
                if sign == 0 and step%100 == 0:
                    self.assertAlmostEqual(distance(x), 16/(1+(step*0.005)**2), places=7)

    def test_full_state_record_then_escape(self):
        horizon, budget = 3, 1e-4
        epsilon = sqrt(budget/(2*exp(3*horizon)))
        x = 0., 0., 2+epsilon, -2-epsilon
        peak = 0
        for i in range(40001):
            t = i*0.001
            if t <= horizon:
                a, v = 2*atan(t), 2/(1+t*t)
                error = sum((p-q)**2 for p, q in zip(x, (a, -a, v, -v)))
                self.assertLessEqual(error, budget)
            else:
                peak = max(peak, distance(x))
            x = advance(x, 0.001)
        self.assertGreater(peak, 16)

    def test_polynomial_energy_window(self):
        for horizon in (2, 5, 10, 20):
            delta = 1/(1+horizon)**4
            speed = sqrt(4+delta)
            x = 0., 0., speed, -speed
            for i in range(horizon*500+1):
                t = i/500
                a, v = 2*atan(t), 2/(1+t*t)
                self.assertLessEqual((x[0]-a)**2, delta*t*(1+t)+1e-13)
                error = sum((p-q)**2 for p, q in zip(x, (a, -a, v, -v)))
                self.assertLessEqual(error, 10*delta*(1+horizon)**2)
                x = advance(x, 0.002)
