import unittest
from math import acos, cos, sin, pi, sqrt, fsum
from atlas.harmonic_inverse import angles, histogram, recover


def rms(xs, weights, truth):
    left = sorted(zip(xs, weights))
    target = sorted(truth)
    cost = z = 0.
    for x, p in left:
        for i, y in enumerate(target):
            cost += (x-y)**2*max(0., min(z+p, (i+1)/len(target))-max(z, i/len(target)))
        z += p
    return sqrt(cost)


def read(a, k):
    return [fsum(cos(l*x) for x in a)/len(a) for l in range(1, k+1)]


class Harmonic(unittest.TestCase):
    def test_kernel(self):
        for k in (1, 5, 20, 60):
            x = .82
            grid, w = histogram(read([x], k))
            self.assertAlmostEqual(sum(w), 1)
            self.assertGreaterEqual(min(w), 0)
            self.assertLessEqual(sum(p*(z-x)**2 for z,p in zip(grid,w)),
                                 (pi**2/(2*(k+2)))**2)

    def test_noise(self):
        for k in (8, 32, 128):
            eps = .004
            data = read([.1, .2, .3], k)
            g, p = histogram(data)
            _, q = histogram([x+eps*sin(6*i) for i,x in enumerate(data)])
            w1 = g[1]*sum(abs(sum(p[:j])-sum(q[:j])) for j in range(1,len(g)))
            self.assertLessEqual(w1, pi*eps)

    def test_snapshot(self):
        speeds = [0, .5, .5, 1.6, 2, 2.8, 4]
        t = .25
        a = angles(speeds, [1/7]*7, t, 512)
        for k in (32, 64, 128, 256):
            data = [x+(-1)**i/k**2 for i,x in enumerate(read(a,k))]
            x, w = recover(data, t, 4)
            loss = rms(x, w, speeds)
            self.assertLess(loss, 4/7**5 + 7/(6*t)*(pi**2/(2*(k+2))+pi/k))

    def test_matching(self):
        for k in (3, 15, 31):
            m = k+1
            a, b = cos(.25), cos(.75)
            laws = [[acos((a+b+(a-b)*cos((2*j+p)*pi/m))/2) for j in range(m)]
                    for p in (0,1)]
            for x,y in zip(*[read(law,k) for law in laws]):
                self.assertAlmostEqual(x,y)
            self.assertAlmostEqual(sum(abs(x-y) for x,y in zip(*map(sorted,laws))), .5)
