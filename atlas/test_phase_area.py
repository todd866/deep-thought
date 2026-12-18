"""Independent coordinate evaluations of the triangle argument."""
from cmath import exp
from math import pi
from random import Random
import unittest
from atlas.private_phase import chord
from atlas.suffix_loss import limits, score

ROOTS = [exp(2j*pi*j/3) for j in range(3)]


def coeff(t):
    return (sum(t)/3, sum(x*w.conjugate() for x,w in zip(t,ROOTS))/3,
            sum(x*w for x,w in zip(t,ROOTS))/3)


def area(t):
    return ((t[1]-t[0]).conjugate()*(t[2]-t[0])).imag


class Area(unittest.TestCase):
    def test_asymmetric_triangles(self):
        rng = Random(2026)
        for _ in range(300):
            outer = [complex(rng.random(),rng.random()) for _ in ROOTS]
            rows = [[rng.random() for _ in ROOTS] for _ in ROOTS]
            def image(t):
                return [sum(x*p for x,p in zip(t,row))/sum(row) for row in rows]
            inner = image(outer)
            _,a,b = coeff(image(ROOTS))
            _,f,g = coeff(outer)
            self.assertGreaterEqual(a.real,-.500000000001)
            self.assertAlmostEqual(coeff(inner)[1],f*a+g*b.conjugate())
            self.assertAlmostEqual(area(inner),area(outer)*(abs(a)**2-abs(b)**2))

    def test_each_backward_cut_tight(self):
        t = ROOTS
        angle = pi/3
        for k in range(1,10):
            t = [sum(p*t[(i+j)%3] for j,p in chord(angle,3))*exp(-1j*angle)
                 for i in range(3)]
            self.assertAlmostEqual(area(t)/area(ROOTS),4**(-k))
            self.assertAlmostEqual(score(3,[angle]*k),2**(-k))
            self.assertEqual(limits(1,k),(2**(-k),)*2)

    def test_no_turn_control(self):
        # Identity updates retain area but violate the rotating constraint.
        # A half turn of input reverses the derotated decoder while
        # preserving its area. Averaging the two triples collapses it.
        opposite = [z*exp(-1j*pi) for z in ROOTS]
        self.assertAlmostEqual(area(opposite),area(ROOTS))
        self.assertAlmostEqual(area([(x+y)/2 for x,y in zip(ROOTS,opposite)]),0)
        self.assertLess(score(3,[0,pi],lambda a,w: [(0,1)]),0)
