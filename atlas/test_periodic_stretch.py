"""Check the periodic field independently by finite differences."""
from math import sin, cos, pi, sqrt, exp, log
import unittest


def field(nu, t, x, y, z):
    d = exp(-nu*t)
    v = [d*(sin(z)+cos(y)), d*(sin(x)+cos(z)), d*(sin(y)+cos(x))]
    return v + [-sum(a*a for a in v)/2]


def rates(nu, p):
    h = 0.0002
    f = field(nu, *p)
    def shift(i, dx):
        q = list(p)
        q[i] += dx
        return field(nu, *q)
    pairs = [(shift(i,h), shift(i,-h)) for i in range(4)]
    dt, *grad = [[(a-b)/(2*h) for a,b in zip(u,v)] for u,v in pairs]
    lap = [sum(a[i]+b[i]-2*f[i] for a,b in pairs[1:])/h**2 for i in range(3)]
    adv = [sum(f[j]*grad[j][i] for j in range(3)) for i in range(3)]
    residual = [dt[i]+adv[i]+grad[i][3]-nu*lap[i] for i in range(3)]
    return max(map(abs, residual)), sum(f[i]*adv[i] for i in range(3)), sum(
        f[i]*(dt[i]+adv[i]) for i in range(3))


class Periodic(unittest.TestCase):
    def test_cell(self):
        for nu in (0., 0.01, 1.5):
            for t in (0., 0.3):
                p = (0.42, 0.98, -0.26)
                err, rate, _ = rates(nu, (t,*p))
                self.assertLess(err, 3e-7)
                self.assertAlmostEqual(rate, -rates(nu, (t,*(x+pi for x in p)))[1], places=8)

    def test_threshold(self):
        # Approach the stagnation point along the diagonal.
        x = -pi/4 + 0.05
        for s in (-1,1):
            _, stretch, change = rates(sqrt(2)+s*0.01, (0.,x,x,x))
            self.assertGreater(stretch, 0)
            self.assertLess(change*s, 0)

    def test_end_of_growth(self):
        for nu in (0.1, 0.6, 1.25):
            end = log(sqrt(2)/nu)/nu
            x = -pi/4 + 0.05
            for sign in (-1, 1):
                t = end + sign*0.01/nu
                _, stretch, change = rates(nu, (t, x, x, x))
                self.assertGreater(stretch, 0)
                self.assertLess(sign*change, 0)
                opposite = rates(nu, (t, x+pi, x+pi, x+pi))[2]
                energy = -field(nu, t, x, x, x)[3]
                self.assertAlmostEqual(change + opposite, -4*nu*energy, places=8)
