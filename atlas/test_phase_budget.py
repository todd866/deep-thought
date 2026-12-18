import unittest
from math import pi, sin, cos, prod, fsum, dist
from random import Random
from atlas.phase_budget import A, envelope, extremal, required, dirichlet_floor
from atlas.phase_parity import product_correlation, gate


class PhaseBudget(unittest.TestCase):
    def test_integrals(self):
        m = 20000
        for n in (3, 7, 23):
            for slope in (.1, 1, 10):
                # Integrate the survival law over the capped response.
                end = min(.9, A*slope)
                value = end/m*fsum((1-(i+.5)*end/(m*A*slope))**n for i in range(m))
                self.assertAlmostEqual(value, envelope(n, slope), places=7)
            # The survival probability of the first spacing is (1-t/A)^n.
            second = A/m*fsum(2*A*(i+.5)/m*(1-(i+.5)/m)**n for i in range(m))
            self.assertAlmostEqual(second*dirichlet_floor(n, 1), 1, places=6)

    def test_extremal(self):
        rng = Random(817)
        for n in (3, 7, 20):
            slope = required(n)
            for _ in range(200):
                x = [rng.uniform(-pi, pi) for _ in range(n)]
                y = [a+rng.uniform(-.03,.03) for a in x]
                self.assertLessEqual(abs(extremal(x,slope)-extremal(y,slope)),
                                     slope*dist(x,y)+1e-12)
                j = min(range(n), key=lambda i: abs(cos(x[i])))
                y = x.copy()
                y[j] = pi-x[j]
                self.assertAlmostEqual(extremal(x,slope)+extremal(y,slope), 2)
                y[j] = x[j]+pi
                self.assertAlmostEqual(extremal(x,slope)+extremal(y,slope), 2)

    def test_threshold_and_smooth_witness(self):
        for n in (3, 10, 100, 1000):
            self.assertAlmostEqual(envelope(n, required(n)), .60287865371)
            self.assertLess(product_correlation(n), envelope(n, 9*n))
        self.assertAlmostEqual(required(10**6)/10**6, .6638774, places=6)
        for n in (3, 10, 40):
            d = 1/(10*n)
            for x in (A, A-d, A-5*d, .1):
                g = gate(x, d)
                dg = -sin(x)*d*d/(cos(x)**2+d*d)**1.5
                self.assertLessEqual(n*(.9*dg*g**(n-1))**2, (9*n)**2)
