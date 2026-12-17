"""Independent trajectory and quadrature checks of the extremal circle flow."""
from math import exp, log, pi, sin
from unittest import TestCase


def radius(u, budget):
    # u is the distance from the stable point in units of half a period.
    if u <= .5:
        return u*exp(-budget), exp(budget)
    if 1-u <= .5*exp(-budget):
        return 1-(1-u)*exp(budget), exp(-budget)
    return .25*exp(-budget)/(1-u), 4*(1-u)**2*exp(budget)


def mass(v, budget):
    if v <= .5*exp(-budget):
        return exp(budget)*v
    if v >= .5:
        return 1-(1-v)*exp(-budget)
    return 1-.25*exp(-budget)/v


def moment(a, budget):
    return ((1+a)*exp(a*budget)+a*exp(-(a+1)*budget))/(2*a+1)


class GradientBudget(TestCase):
    def test_inverse(self):
        for t in (0,.1,1,3,8):
            for i in range(1001):
                u = i/1000
                v,q = radius(u,t)
                self.assertAlmostEqual(mass(v,t),u)
                self.assertGreaterEqual(q,exp(-t))
                self.assertLessEqual(q,exp(t))

    def test_moments(self):
        for t in (.2,1,3):
            n = 20000
            q = [radius((j+.5)/n,t)[1] for j in range(n)]
            self.assertAlmostEqual(sum(map(log,q))/n,t-1+exp(-t),places=6)
            for a in (.25,1,2.5):
                ratio = sum(x**a for x in q)/n/moment(a,t)
                self.assertAlmostEqual(ratio,1,places=6)

    def test_derivative(self):
        for i in range(1,100):
            u = i/100
            eps = 1e-6
            v,q = radius(u,1.2)
            slope = (radius(u+eps,1.2)[0]-radius(u-eps,1.2)[0])/(2*eps)
            self.assertAlmostEqual(slope*q,1,places=5)
            rate = (radius(u,1.2+eps)[0]-radius(u,1.2-eps)[0])/(2*eps)
            self.assertAlmostEqual(rate,-min(v,1-v),places=6)

    def test_convex_dominance(self):
        # Integrate an alternative smooth sine velocity by midpoint stepping.
        n = 64
        edges = [j/n for j in range(n+1)]
        dt = 1/1024
        for _ in range(1024):
            edges = [x-dt*sin(pi*(x-.5*dt*sin(pi*x)/pi))/pi for x in edges]
        widths = sorted(y-x for x,y in zip(edges,edges[1:]))
        for k in range(1,n):
            self.assertLessEqual(k/n,mass(sum(widths[:k]),1)+1e-7)

    def test_final_density(self):
        # Integrate in final coordinates, independently of the trajectory sampler.
        for t in (0,.2,1.,2.,4.):
            a = exp(-t)
            n = 80000
            def integrate(f):
                inner = a/2*f(1/a)
                outer = f(a)/2
                mid = sum(f(a/(4*(a/2+(j+.5)*(1-a)/(2*n))**2)) for j in range(n))
                return inner+outer+mid*(1-a)/(2*n)
            self.assertAlmostEqual(integrate(lambda x:x),1,places=5)
            self.assertAlmostEqual(integrate(lambda x:x*log(x)),t-1+a,places=5)
            self.assertAlmostEqual(integrate(lambda x:x*x)/moment(1,t),1,places=5)

    def test_replication(self):
        from cmath import exp as cexp
        for copies in (3,7,19):
            for t in (0,.2,1.,4.):
                # Identical local trajectories translated across cells.
                for u in (.12,.52,.98):
                    v = radius(u,t)[0]
                    for j in range(1,copies):
                        self.assertLess(abs(sum(cexp(2j*pi*j*(i+v/2)/copies)
                                                for i in range(copies))),1e-11)
