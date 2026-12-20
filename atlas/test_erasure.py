"""Back substitution for finite impulse records in the doubling schedule."""
from cmath import sqrt
from unittest import TestCase

from atlas.test_sparse_ear import hear


def impulse(m):
    n = 1 + m//2
    x = [0j]*n
    for k in reversed(range(n)):
        t = 4**k
        full = int(m == 2*k+1) - (hear(x, t)-hear(x, 0)).real
        half = int(m == 2*k) - (hear(x, t/2)-hear(x, 0)).real
        x[k] = complex(-full/2, (full-2*half)/2)
    return x, -hear(x, 0).real


def ends(w):
    if not w:
        return 1, 1
    centre = 1j*w/abs(w)*sqrt(1-abs(w)**2/4)
    return centre + w/2, centre - w/2


class ErasureTest(TestCase):
    def test_fixed_amplitudes(self):
        for m in range(13):
            x, bias = impulse(m)
            c = 1/(1+sum(abs(v)*2**j for j, v in enumerate(x)))
            a, b = [], []
            for j, v in enumerate(x):
                u, w = ends(c*v*2**j)
                for p in (u, w):
                    self.assertAlmostEqual(abs(p), 1)
                a.append(u*2**-j)
                b.append(w*2**-j)
            for k in range(16):
                t = 2**k/2
                self.assertAlmostEqual((hear(a, t)-hear(b, t)).real+c*bias,
                                       c*int(m == k))

    def test_spare_for_finite_prefix(self):
        for m in range(12):
            x, bias = impulse(m)
            self.assertGreater(abs(hear(x, 0.25).real + bias), 1e-10)
            self.assertAlmostEqual(hear(x, 0).real + bias, 0)
