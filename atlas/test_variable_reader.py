from itertools import product
from math import cos, fsum, log2, pi, sin
import unittest
from atlas.joint_reader import bins_contrast
from atlas.variable_reader import lower, upper, bounds


class VariableReader(unittest.TestCase):
    def test_finite_bounds(self):
        for n in (3, 8, 64, 1024):
            for target in (.1, .2, .5, .602879):
                (lo, scale), (hi, k) = bounds(n, target)
                self.assertLess(lo, hi)
                self.assertEqual(lo, lower(n, target, scale))
                self.assertEqual(hi, upper(n, target, k))
        (lo, _), (hi, _) = bounds(64)
        self.assertGreater(lo, 151)
        self.assertLess(hi, 359)

    def test_activation(self):
        # Integrate over the remaining angle bins and their rounding errors.
        m, n, samples = 8, 3, 128
        x = pi/m
        def given_first(t):
            j = int(t/(2*x))
            def term(h):
                width = h*pi/samples
                return sin(width)/width*(sin(h*x)/(h*x))**(n-1)*fsum(
                    (1 if cos((2*(j+i)+1)*x)>0 else -1)*cos(h*(t+2*i*x))
                    for i in range(m))/m
            return .9*(9*term(1)-term(3))/8
        values = [given_first(2*pi*(i+.5)/samples) for i in range(samples)]
        self.assertAlmostEqual(fsum(values)/samples, bins_contrast(n,m), places=12)
        for k in (1, 20, 81):
            gain = max(fsum((values+values)[i:i+k]) for i in range(samples))/samples
            self.assertGreaterEqual(gain+1e-12, k*fsum(values)/samples**2)

    def test_stopped_tree(self):
        # First bit selects a semicircle. On one branch stop, on the other
        # refine the first bin and read every other angle to the same precision.
        m, n = 8, 3
        x = pi/m
        def leaf(indices):
            t = (2*sum(indices)+1)*x
            return .9*(9*cos(t)*(sin(x)/x)**n-cos(3*t)*(sin(3*x)/(3*x))**n)/8
        active = [abs(leaf(idx)) for idx in product(range(m),repeat=n) if idx[0]<m/2]
        contrast = fsum(active)/m**n
        ent = .5 + len(active)*log2(m**n)/m**n
        self.assertAlmostEqual(contrast, bins_contrast(n,m)/2)
        self.assertAlmostEqual(ent, (1+n*log2(m))/2)
        self.assertLessEqual(bounds(n, contrast)[0][0], ent)
