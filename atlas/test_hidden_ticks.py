"""Integrate the full double commutator independently of the scalar solution."""
import unittest
from cmath import exp as cexp
from math import pi, exp

I = range(4)


def diag(v):
    return [[v[i] if i == j else 0j for j in I] for i in I]


def comm(A, B):
    return [[sum(A[i][k]*B[k][j]-B[i][k]*A[k][j] for k in I) for j in I] for i in I]


def go(t, k, a, b, steps=320):
    h = diag((0, .5, -.5, 0))
    ell = diag((0, b, a, a+b))
    r = [[.5 if i in (1, 2) and j in (1, 2) else 0j for j in I] for i in I]
    dt = t/steps

    def rhs(x):
        c, d = comm(h, x), comm(ell, comm(ell, x))
        return [[-1j*c[i][j]-k*d[i][j] for j in I] for i in I]

    def step(d, s):
        return [[r[i][j]+s*d[i][j] for j in I] for i in I]

    for _ in range(steps):
        k1 = rhs(r)
        k2 = rhs(step(k1, dt/2))
        k3 = rhs(step(k2, dt/2))
        k4 = rhs(step(k3, dt))
        r = step([[k1[i][j]+2*k2[i][j]+2*k3[i][j]+k4[i][j] for j in I] for i in I], dt/6)
    return r


class HiddenTicks(unittest.TestCase):
    def test_trajectory_marginals_xx(self):
        for a, b in ((.6, -.15), (.6, .6)):
            for t in (0, .73, pi, 2*pi):
                r = go(t, 1.1, a, b)
                w = .5*cexp(-1.1*(a-b)**2*t-1j*t)
                self.assertAlmostEqual(r[1][2], w, places=6)
                self.assertAlmostEqual(r[2][1], w.conjugate(), places=6)
                self.assertAlmostEqual(sum(r[i][3-i] for i in I), 2*w.real, places=6)
                for i in (0, 1):
                    for j in (0, 1):
                        target = .5 if i == j else 0.
                        self.assertAlmostEqual(r[2*i][2*j]+r[2*i+1][2*j+1], target)
                        self.assertAlmostEqual(r[i][j]+r[i+2][j+2], target)

    def test_mismatch_scaling(self):
        for d in (.15, .35):
            t, k = 2*pi, .8
            z = go(t, k, .4+d, .4)[1][2]
            z2 = go(t, k, .4+2*d, .4)[1][2]
            self.assertAlmostEqual(abs(z2/z), exp(-3*k*d*d*t), places=6)
            self.assertAlmostEqual(abs(z2), abs(go(4*t, k, .4+d, .4, 1280)[1][2]), places=6)
