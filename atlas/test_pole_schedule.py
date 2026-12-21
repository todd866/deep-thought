"""Integrate the Bloch equations directly in fractional pulse time."""
import math
import unittest


def pulse(y, z, width, gap, steps=256):
    def rhs(s, state):
        y, z, _ = state
        theta = math.pi * s**2 * (3 - 2*s)
        # width times the angular drive 2u
        v = 6*math.pi*s*(1-s) + gap*width*math.sin(2*theta)/2
        return -v*z - gap*width*y, v*y, v*v/width

    def shift(base, gradient, dt):
        return tuple(x + dt*d for x, d in zip(base, gradient))

    h = 1/steps
    state = y, z, 0.0
    for i in range(steps):
        s = i*h
        a = rhs(s, state)
        b = rhs(s+h/2, shift(state, a, h/2))
        c = rhs(s+h/2, shift(state, b, h/2))
        d = rhs(s+h, shift(state, c, h))
        state = shift(state, (u+2*v+2*w+x for u,v,w,x in zip(a,b,c,d)), h/6)
    return state


class PoleSchedule(unittest.TestCase):
    def test_peak_drive_with_cumulative_cap(self):
        g, W, scale = 2., 4., .12
        for p in (1.1, 1.5, 2.):
            y, z, elapsed, cost, active = 0., 1., 0., 0., 0.
            for k in range(1, 33):
                width = scale/(k*math.log(k+1)**p)
                lower = 6*math.pi**2/(5*width)
                upper = lower + g*g*width/4
                wait = upper/W
                elapsed += wait
                active += width
                old = z
                y, z, e = pulse(y*math.exp(-g*wait), z, width, g)
                self.assertLess(abs(y), 1e-8)
                self.assertGreaterEqual((-1)**k*z, math.exp(-g*active))
                self.assertLessEqual(g*abs(z-old)**2, e*(old**2-z**2)/2 + 1e-7)
                self.assertLessEqual(lower-1e-8, e)
                self.assertLessEqual(e, upper+1e-8)
                cost += e
                self.assertLessEqual(cost, W*elapsed+1e-7)
                elapsed += width
