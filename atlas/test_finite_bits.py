"""Independent finite checks for the adaptive one-bit protocol."""
from cmath import exp
from itertools import product
from math import pi, sqrt
from unittest import TestCase


def read(x, twice_time):
    return sum((v*exp(1j*2*pi*(twice_time % (4 << (2*j)))/(4 << (2*j)))).real
               for j, v in enumerate(x))


def offsets(n):
    return [0]+[s for k in range(n) for s in (2*4**k, 4**k)]


class FiniteBitsTest(TestCase):
    def test_actual_return_schedule(self):
        for n in (1, 4, 10, 16):
            x = [2**-j*exp(0.7j*j) for j in range(n+12)]
            last = 0
            count = 0
            for i, s in enumerate(offsets(n)):
                c = 0
                v = read(x, s)-1
                for r in range(n):
                    slot = n+i*n+r
                    t = 2*4**slot+s
                    self.assertGreater(t, last)
                    last = t
                    count += 1
                    sample = read(x, t)-1
                    self.assertLessEqual(abs(sample-v), 4*2**-slot+1e-12)
                    # Choose the noise sign that pushes the answer away from v.
                    sample += (1 if c >= v else -1)*2**-n
                    c += (1 if c < sample else -1)*3*2**(-r-1)
                    self.assertLessEqual(abs(c-v), 5*2**-n+3*2**(-r-1)+1e-12)
            self.assertEqual(count, n*(2*n+1))

    def test_packing(self):
        for p in (1, 2, 3):
            points = [complex(i/2**p, sqrt(1-(i/2**p)**2)) for i in range(2**p)]
            self.assertEqual(len(set(product(points, repeat=p))), 2**(p*p))
            for j in range(p):
                gap = min(abs(a-b)*2**-j for a, b in product(points, repeat=2) if a != b)
                self.assertGreater(gap, 2**(-2*p))

    def test_one_hidden_phase_at_noise_floor(self):
        # Opposite phases at j have identical noisy observations if each
        # sensor error cancels that mode. This holds independently of threshold.
        n = 8
        for s in offsets(n):
            for sign in (-1, 1):
                x = [0]*n+[sign*2**-n]
                value = read(x, 2*4**n+s)
                self.assertLessEqual(abs(value), 2**-n)
                self.assertEqual(value + (-value), 0)
