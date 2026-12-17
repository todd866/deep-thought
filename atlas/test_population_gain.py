"""Independent finite sums for the normalized balanced dynamics."""
from math import cos, sin, sqrt
from itertools import product
import unittest


def terms(a, w):
    n = len(a)
    c = 1+sum(map(cos, a))/n
    scale = c/sqrt(sum(x*x for x in w)/n)
    v = [x*scale for x in w]
    slope = -sum(sin(x)*u for x,u in zip(a,v))/n
    spread = c*c*sum((cos(x)-c+1)**2 for x in a)/n
    cross = sum((sin(x)*u-sin(y)*z)**2 for x,z in zip(a,v)
                for y,u in zip(a,v))/(2*n*n)
    return c**3*(2-c)-slope**2, spread, cross


class PopulationGain(unittest.TestCase):
    def test_hidden_signs_saturate(self):
        for signs in product((-1, 1), repeat=6):
            for d in terms([s*.8 for s in signs], signs):
                self.assertAlmostEqual(d, 0)

    def test_separate_defects(self):
        # Unequal angles with velocities parallel to the sine vector.
        a = [.3, .9, -.4]
        total, spread, cross = terms(a, list(map(sin,a)))
        self.assertGreater(spread, 0)
        self.assertAlmostEqual(total, spread)
        self.assertAlmostEqual(cross, 0)
        # Equal angles with unequal velocities.
        total, spread, cross = terms([.7]*3, [1,-2,3])
        self.assertGreater(cross, 0)
        self.assertAlmostEqual(total, cross)
        self.assertAlmostEqual(spread, 0)

    def test_endpoint_caveat(self):
        # An instantaneous zero deficit at launch does not select velocities.
        self.assertEqual(terms([0.,0.], [1.,2.]), (0.,0.,0.))

    def test_delay_after_launch(self):
        # Integrate the original second-order equations, without projecting
        # back onto the critical energy level or enforcing the speed bound.
        def rhs(y):
            c = 1 + sum(map(cos, y[:3]))/3
            return y[3:] + [-c*sin(x) for x in y[:3]]

        h = .002
        for w in ([1, -1, 1], [1, 2, -3], [0, 0, 1]):
            scale = sqrt(12/sum(u*u for u in w))
            y = [0.]*3 + [scale*u for u in w]
            delay = 0.
            peak = 0.
            integral = last_v = last_budget = last_integral = 0.
            for j in range(1, 2001):
                def advance(k, dt):
                    return [a+dt*b for a,b in zip(y,k)]
                a = rhs(y)
                b = rhs(advance(a,h/2))
                c = rhs(advance(b,h/2))
                d = rhs(advance(c,h))
                y = advance([i+2*j1+2*k+l for i,j1,k,l in zip(a,b,c,d)],h/6)
                readings = list(map(cos, y[:3]))
                mean = sum(readings)/3
                v = sum((x-mean)**2 for x in readings)/3
                integral += h*(last_v+v)/2
                peak = max(peak, v)
                last_v = v
                if j % 50:
                    continue
                gain = 1 + mean
                t = j*h
                gap = 1+t*t-2/gain
                budget = 4*t*gap
                self.assertLessEqual(integral-last_integral, budget-last_budget+1e-9)
                self.assertLessEqual(integral, gap/t+1e-9)
                last_integral, last_budget = integral, budget
                # A downward measurement error must be restored in the upper bound.
                observed = gain - .0003
                upper = observed + .0005
                noisy_cap = min(4*t, 1/t)*(1+t*t-2/upper)
                self.assertLessEqual(integral, noisy_cap+1e-9)
                self.assertLessEqual(peak**1.5, 6*integral+1e-9)
                self.assertLessEqual(peak**1.5, 6*noisy_cap+1e-9)
                new = j*h - sqrt((2-gain)/gain)
                self.assertGreaterEqual(new, delay-1e-9)
                if w[1] == -1:
                    self.assertAlmostEqual(new, 0., places=9)
                else:
                    self.assertGreater(new, 1e-5)
                delay = new

    def test_sparse_launch_scaling(self):
        from math import atan, pi
        # Quadrature of dt/da independently checks the crossing-time formula.
        for n in (2, 10, 1000, 1000000):
            e = 1/n
            t = sqrt(e/(1-e))*atan(sqrt(1-e))
            da = pi/4096
            numeric = sum(da*sqrt(e)/(2-e+e*cos((j+.5)*da)) for j in range(2048))
            self.assertAlmostEqual(numeric, t, places=7)
            v = e*(1-e)
            rate = 2*e*(1-e)*(2-e)/sqrt(e)
            self.assertLess(rate/sqrt(v), 4)
            # Stable form of 1+t²-2/(2-e).
            cap = 4*t*(t*t-e/(2-e))
            self.assertLessEqual(v**1.5, 6*cap)
        self.assertAlmostEqual(rate/sqrt(v), 4, places=5)
        self.assertAlmostEqual(cap/e**1.5, pi*(pi*pi/16-.5), places=5)
