from fractions import Fraction as Q
from math import comb
import unittest


def differences(samples):
    while samples:
        yield samples[0]
        samples = [b-a for a,b in zip(samples, samples[1:])]


class GlobalModeTests(unittest.TestCase):
    def test_two_frequency_budget(self):
        for n in range(2, 19):
            # Exact powers of two complex numbers on the unit circle.
            def powers(q):
                z = (Q(1), Q(0))
                c, s = (1-q*q)/(1+q*q), 2*q/(1+q*q)
                for _ in range(2*n+1):
                    yield z
                    z = c*z[0]-s*z[1], s*z[0]+c*z[1]
            for axis in [0,1]:
                f = [a[axis]-b[axis] for a,b in zip(powers(Q(1,2*n)),powers(Q(1,3*n)))]
                d = list(differences(f))
                eps = max(map(abs,f[:n+1]))
                for j, value in enumerate(d):
                    self.assertLessEqual(abs(value),2*Q(1,n)**j)
                    if j <= n:
                        self.assertLessEqual(abs(value),2**j*eps)
                self.assertEqual(sum(comb(2*n,j)*v for j,v in enumerate(d)),f[-1])
                self.assertLessEqual(abs(f[-1]),4**n*(2**n*eps+2*Q(1,n)**(n+1)))
