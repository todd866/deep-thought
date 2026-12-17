from math import cos,pi,sin,sqrt
from random import Random
from unittest import TestCase

from models.square_cue import PLANAR,IDEAL
from models.square_ring import angles,calibrate,deficit,direct_score,normalized,sensitivity_squared


class RingTest(TestCase):
    def test_even_and_odd(self):
        for n in range(3,34):
            w = [1]*n
            loss = sqrt(2)/8*(1-cos(pi/(4*n))) if n%2 else 0
            self.assertAlmostEqual(deficit(w),loss)
            self.assertAlmostEqual(direct_score(w),IDEAL-loss)
            self.assertEqual(sensitivity_squared(w),n*n/4 if n%2 else float('inf'))
        self.assertAlmostEqual(direct_score([1]*3),(PLANAR+IDEAL)/2)
        with self.assertRaises(ValueError):
            calibrate([0]*4)

    def test_weighted_rings(self):
        rng = Random(17)
        for n in range(3,22,2):
            for _ in range(10):
                w = normalized(10**rng.uniform(-3,3) for i in range(n))
                d = angles(w)
                self.assertAlmostEqual(sum(d),pi/2)
                slopes = [p*sin(x/2) for p,x in zip(w,d)]
                self.assertAlmostEqual(min(slopes),max(slopes))
                loss = deficit(w)
                self.assertAlmostEqual(direct_score(w),IDEAL-loss)
                v = sensitivity_squared(w)
                self.assertGreaterEqual(v*loss,sqrt(2)/32*(1-1/sqrt(2))-1e-12)
                self.assertLessEqual(v*loss,sqrt(2)*pi*pi/1024+1e-12)
                # Unit energy perturbation attaining the sensitivity at vertex zero.
                b = [(-1)**j/(2*p*sqrt(v)) for j,p in enumerate(w)]
                self.assertAlmostEqual(sum(p*x*x for p,x in zip(w,b)),1)
                self.assertAlmostEqual(calibrate(b)[0],sqrt(v))

    def test_recovery(self):
        for n in (3,5,9):
            x = [-1-i/20 for i in range(n)]
            b = [x[i]+x[(i+1)%n] for i in range(n)]
            for a,y in zip(x,calibrate(b)):
                self.assertAlmostEqual(a,y)
