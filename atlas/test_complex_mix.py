"""Direct checks of both quadratures, with endpoint errors and phase rotations."""
from cmath import exp
from itertools import product
from unittest import TestCase


def observe(z, eps, signs):
    m = [abs(x)+s*eps for x,s in zip(z,signs)]
    h = max(range(len(m)),key=m.__getitem__)
    r = m[h]
    out = []
    errors = iter(signs[len(m):])
    for i,x in enumerate(z):
        if i == h:
            out.append(r)
            continue
        p = abs(z[h]+x)+next(errors)*eps
        q = abs(z[h]-1j*x)+next(errors)*eps
        if r <= 7*eps:
            out.append(0j)
        else:
            out.append(complex(p*p-r*r-m[i]*m[i],q*q-r*r-m[i]*m[i])/(2*r))
    u = abs(z[h])/z[h] if z[h] else 1
    return max(abs(a-u*b) for a,b in zip(out,z))


class TestComplexMix(TestCase):
    def test_polarization(self):
        for xs in ((0,0,0),(1,1j,-1j),(7,6j,8),(-3+4j,5j,1-5j),(2,3j,100j)):
            for phi in (0,0.81,2.71):
                z = [x*exp(1j*phi) for x in xs]
                for eps in (0,0.01,1):
                    for signs in product((-1,1),repeat=7):
                        self.assertLessEqual(observe(z,eps,signs),8*eps+1e-10)

    def test_orientation(self):
        for a,b in product(range(-10,11), repeat=2):
            self.assertEqual(abs(a+1j*b),abs(a-1j*b))
        self.assertEqual((abs(1-1j*1j),abs(1+1j*1j)),(2,0))
