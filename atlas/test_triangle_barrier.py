"""Check tangent-line intercepts in actual coordinates."""
from math import acos, cos, pi, sin, sqrt
import unittest
from atlas.suffix_loss import score


def intercept(a, phi):
    b = sqrt(1-a*a)
    u,v = cos(phi),sin(phi)
    k = 1/sqrt(16*a*a-1)
    # Intersect each outer edge with the corresponding line through
    # (a,0) tangent to the radius-1/4 disk.
    def hit(sign):
        q = b/(b+k*(a+u)-sign*v)
        x = a-q*(a+u)
        y = sign*b*(1-q)+q*v
        return x,y
    x,y = hit(1)
    z,w = hit(-1)
    return (z*y-x*w)/(y-w)


class TriangleBarrier(unittest.TestCase):
    def test_medial_contact(self):
        self.assertAlmostEqual(intercept(.5,0),-.25)

    def test_widest_gaps(self):
        for i in range(1,250):
            a = .25+i/1000
            for j in range(-20,21):
                phi = j*(3*acos(a)-pi)/20
                self.assertGreater(intercept(a,phi),-.25)

    def test_two_round_attainment(self):
        angles = [j*pi/30 for j in range(60)]
        self.assertAlmostEqual(min(score(3,[x,y]) for x in angles for y in angles),.25)
