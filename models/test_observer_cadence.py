from itertools import product
from math import exp, log, pi, sqrt, cos, sin
from random import Random
import unittest

from observer_cadence import detect, grid, terms, log_second


class Cadence(unittest.TestCase):
    def test_exact_alias(self):
        for m in (1, 2, 8, 35):
            self.assertEqual(terms(m, m, .5), (0, [0.]*m))

    def test_mixture(self):
        for m in (1, 2, 4):
            for n in (m+1, 3*m, 7*m+1):
                h, a = terms(m, n, 2)
                signs = list(product((-1,1), repeat=m))
                avg = sum(exp(h+sum(x*y*z for x,y,z in zip(s,t,a)))
                          for s in signs for t in signs)/len(signs)**2
                self.assertAlmostEqual(log(avg), log_second(m,n,2))
                self.assertLessEqual(log(avg), h+sum(z*z for z in a)/2+1e-12)

    def test_grid(self):
        def moving(t):
            return sin(2*pi*t), 0, cos(2*pi*t)
        for height in (False, True):
            rng = Random(42)
            self.assertGreater(grid(pi, .1, height)[1], 1)
            for _ in range(20):
                self.assertFalse(detect(pi,.1,lambda _: (0,0,1),rng,height))
                self.assertTrue(detect(pi,.1,moving,rng,height))

    def test_scaling(self):
        for m in (16, 64, 256):
            n = int(m*sqrt(m))
            h, a = terms(m, n, 1)
            self.assertAlmostEqual(h, 1.5*n*((2*m-1)/m**2)**2)
            self.assertTrue(0.5 < log_second(m,n,1) < 10)


if __name__ == "__main__":
    unittest.main()
