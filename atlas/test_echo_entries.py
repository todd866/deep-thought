"""Event counting for a straight log-prime orbit on a two-dimensional torus."""
from math import cos, fsum, gamma, hypot, log, pi, sqrt
from unittest import TestCase


def volume(m):
    return pi**(m/2)/gamma(1+m/2)


def rates(m,R,v):
    occupancy = volume(m)*(R/(2*pi))**m
    frequency = v*volume(m-1)*R**(m-1)/(2*pi)**m
    return occupancy,frequency,occupancy/frequency


def visits(turns,R):
    # Lift to the plane. Near each vertical lattice line only one lattice
    # centre can meet the tube for the chosen radius. Exclude endpoint visits.
    a,b = log(5),log(2)
    v = hypot(a,b)
    assert 2*R*v/a < 2*pi
    for j in range(1,turns):
        k = round(j*b/a)
        impact = 2*pi*(j*b-k*a)/v
        if abs(impact) < R:
            half = sqrt(R*R-impact*impact)
            t = 2*pi*(j*a+k*b)/v**2
            yield t-half/v,2*half/v,impact/R


class EchoEntries(TestCase):
    def test_lifted_orbit(self):
        a,b = log(5),log(2)
        turns,R = 100000,.4
        T = 2*pi*turns/a
        obs = list(visits(turns,R))
        occ,rate,duration = rates(2,R,hypot(a,b))
        self.assertAlmostEqual(len(obs)/(T*rate),1,delta=.003)
        self.assertAlmostEqual(fsum(d for _,d,_ in obs)/(T*occ),1,delta=.003)
        self.assertAlmostEqual(fsum(d for _,d,_ in obs)/len(obs)/duration,1,delta=.003)
        self.assertAlmostEqual(fsum(x*x for _,_,x in obs)/len(obs),1/3,delta=.003)
        squared = fsum((d*hypot(a,b)/R)**2 for _,d,_ in obs)/len(obs)
        self.assertAlmostEqual(squared,8/3,delta=.004)
        for t,d,_ in obs[::100]:
            for u in (t,t+d):
                self.assertAlmostEqual(hypot(a*u-2*pi*round(a*u/(2*pi)),
                                             b*u-2*pi*round(b*u/(2*pi))),R)

    def test_flux_weight(self):
        for m in range(2,101):
            absolute = 2*sqrt(m)*volume(m-1)/(m*volume(m))
            self.assertGreaterEqual(absolute,9/16)
            self.assertLess(2/absolute**2,7)
        for j in range(4096):
            x = 10*cos(2*pi*j/4096)
            self.assertLessEqual(12*x*x-x**4,16*abs(x)+1e-12)

    def test_three_prime_example(self):
        v = hypot(log(2),log(3),log(5))
        _,freq,duration = rates(3,.1,v)
        self.assertAlmostEqual(1/freq,3817.551969,places=6)
        self.assertAlmostEqual(duration,.06446648,places=8)
