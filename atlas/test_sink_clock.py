"""RK4 Lindblad: i/j clock, dephase, absorbing ± sinks."""
import unittest
from math import exp, sqrt


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def dag(A):
    return [[A[j][i].conjugate() for j in range(4)] for i in range(4)]


def add(A, B, s=1.0):
    return [[A[i][j] + s * B[i][j] for j in range(4)] for i in range(4)]


def dissip(r, L):
    Ld = dag(L)
    L2 = mul(Ld, L)
    LrLd = mul(mul(L, r), Ld)
    left = mul(L2, r)
    right = mul(r, L2)
    return add(LrLd, add(left, right), -0.5)


def evolve(w, g, k, phase, sign, steps=320, dt=.05):
    """Full matrix RK4 with a fixed phase for the two jump operators."""
    H = [[0j]*4 for _ in range(4)]
    H[0][0], H[1][1] = w/2, -w/2
    D = [[0j]*4 for _ in range(4)]
    D[0][0], D[1][1] = sqrt(g/2), -sqrt(g/2)
    jumps = [D]
    for index, outcome in ((2, 1), (3, -1)):
        L = [[0j]*4 for _ in range(4)]
        L[index][0] = sqrt(k/2)
        L[index][1] = outcome*phase.conjugate()*sqrt(k/2)
        jumps.append(L)

    def rhs(r):
        comm = add(mul(H, r), mul(r, H), -1)
        out = [[-1j*v for v in row] for row in comm]
        for jump in jumps:
            out = add(out, dissip(r, jump))
        return out

    r = [[0j]*4 for _ in range(4)]
    r[0][0] = r[1][1] = .5
    r[0][1] = r[1][0] = sign*.5
    yield r
    for _ in range(steps):
        a = rhs(r)
        b = rhs(add(r, a, dt/2))
        c = rhs(add(r, b, dt/2))
        d = rhs(add(r, c, dt))
        r = add(r, add(add(a, d), add(b, c), 2), dt/6)
        yield r


class SinkClock(unittest.TestCase):
    def run_case(self, g, phase, sign, k=1, w=3):
        from cmath import exp as cexp
        last = [0., 0.]
        for n, r in enumerate(evolve(w, g, k, phase, sign)):
            t = .05*n
            self.assertAlmostEqual(sum(r[i][i] for i in range(4)), 1)
            self.assertAlmostEqual(r[0][0]+r[1][1], exp(-k*t), delta=1e-6)
            for j in range(2):
                self.assertGreaterEqual(r[2+j][2+j].real, last[j]-1e-10)
                last[j] = r[2+j][2+j].real
            pole = k+g+1j*w
            expected = sign*phase*k/pole*(1-cexp(-pole*t))
            self.assertAlmostEqual(last[0]-last[1], expected.real, delta=5e-6)
        return last[0]-last[1]

    def test_phase_selection(self):
        fixed, best = [], []
        for g in (0., 2., 5.):
            pole = 1+g+3j
            fixed.append(self.run_case(g, 1, 1))
            best.append(self.run_case(g, pole/abs(pole), 1))
            self.assertAlmostEqual(best[-1], 1/abs(pole), delta=5e-6)
        self.assertGreater(fixed[1], max(fixed[0], fixed[2]))
        self.assertGreater(best[0], best[1])
        self.assertGreater(best[1], best[2])
        self.assertAlmostEqual(self.run_case(2., 1, -1), -fixed[1])

    def test_no_capture(self):
        self.assertEqual(self.run_case(1., 1, 1, k=0), 0)
