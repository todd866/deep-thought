"""Check the physical turn time by two independent quadratures."""
from math import atan, exp, cos, gamma, pi, sin, sqrt
import unittest


def midpoint(f, length, n):
    h = length/n
    return h*sum(f((i+0.5)*h) for i in range(n))


def scaled_time(delta):
    # y = tan(u) after rescaling near the inverted position.
    def integrand(u):
        return 4/sqrt((cos(u)**2 + sqrt(delta)*sin(u)**2)**2 + 4*sin(u)**4)
    return midpoint(integrand, pi/2, 1024)


class TwinEscape(unittest.TestCase):
    def test_physical_quadrature(self):
        for delta in [1, 0.1, 1e-4, 1e-8]:
            direct = midpoint(lambda a: 1/sqrt(delta+(1+cos(a))**2), 2*pi, 16384)
            self.assertAlmostEqual(direct*delta**0.25, scaled_time(delta), places=9)

    def test_turn_scaling(self):
        for k in range(13):
            scaled = scaled_time(10.**(-4*k))
            self.assertTrue(2*pi/sqrt(3) <= scaled <= 2*pi)

    def test_window_and_escape(self):
        # E=4, T=4, H=6 and excess speed 1e-5.
        eps = 1e-5
        delta = eps*(4+eps)
        self.assertLess(2*eps**2, 4/(8*exp(18)))
        turn = scaled_time(delta)/delta**0.25
        self.assertGreater(turn, 6)
        self.assertGreater(16+4*delta, 16)


def offset(budget, delta=0.0):
    """Locate the outgoing boundary in angle coordinates by bisection."""
    turn = scaled_time(delta)/delta**0.25 if delta else None
    low, high = 0., pi
    for _ in range(48):
        angle = (low+high)/2
        remaining = midpoint(lambda x: 1/sqrt(delta+(1+cos(x))**2), angle, 2048)
        t = turn-remaining if delta else None
        ref_angle, ref_speed = (2*atan(t), 2/(1+t*t)) if delta else (pi, 0.)
        gap = 2*pi-angle-ref_angle
        dv = sqrt(delta+(1+cos(angle))**2)-ref_speed
        if 2*(gap*gap+dv*dv) > budget:
            low = angle
        else:
            high = angle
    return remaining


class ExitProfile(unittest.TestCase):
    def test_limit_and_offset(self):
        constant = gamma(0.25)**2/sqrt(2*pi)
        self.assertAlmostEqual(scaled_time(0), constant, places=11)
        for budget in (0.5, 2., 8.):
            s = offset(budget)
            self.assertAlmostEqual(2*((pi-2*atan(s))**2+4/(1+s*s)**2), budget, places=5)
            errors = []
            for r in (0.01, 0.001, 0.0001):
                exit_time = scaled_time(r**4)/r-offset(budget, r**4)
                errors.append(abs(exit_time-(constant/r-s)))
            self.assertLess(errors[1], 0.15*errors[0])
            self.assertLess(errors[2], 0.15*errors[1])
