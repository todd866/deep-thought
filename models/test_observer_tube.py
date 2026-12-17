from cmath import exp
from math import pi, sqrt
import unittest

from observer_tube import radius, witness


class Tube(unittest.TestCase):
    def test_boundary(self):
        for b in (1/32, 1/8, 1/4, 1/2, 3/4, 1):
            self.assertAlmostEqual(radius(b, 2*b), 1-sqrt(1-b*b))
            self.assertLess(radius(1/b-1e-5, 2*b), 1)
            self.assertEqual(radius(1/b, 2*b), 1)
        self.assertEqual(radius(100, 0), 0)

    def test_full_paths(self):
        for error in (0, .125, .25, .5, 1.5, 2):
            for x in (0, .05, .125, .25, 1, 3, 8, 10, 16):
                for j in range(129):
                    (z,w),(u,v) = witness(x,error,x*j/128)
                    self.assertAlmostEqual(abs(z)**2 + abs(w)**2, 1)
                    self.assertAlmostEqual(z.conjugate()*u + w.conjugate()*v, 0)
                    self.assertLessEqual(abs(u)**2 + abs(v)**2, 1+1e-12)
                    self.assertLessEqual(2*abs(w), error+1e-12)
                self.assertAlmostEqual(w, 0)
                self.assertAlmostEqual(z, exp(1j*pi*radius(x,error)))

    def test_velocity_matches_path(self):
        # q is physical distance / π. Check either side of the inserted arc.
        for q in (.03, .35, 7.96):
            h = 1e-6
            before, after = (witness(8, .25, q+t)[0] for t in (-h, h))
            velocity = witness(8, .25, q)[1]
            for a, b, v in zip(before, after, velocity):
                self.assertLess(abs((b-a)/(2*pi*h)-v), 1e-7)

    def test_joins(self):
        for q in (1/16, 8-1/16):
            left, right = (witness(8, .25, q+h) for h in (-1e-9,1e-9))
            for u,v in zip(left,right):
                for a,b in zip(u,v):
                    self.assertLess(abs(a-b), 1e-6)


if __name__ == "__main__":
    unittest.main()
