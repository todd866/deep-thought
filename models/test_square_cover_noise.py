import unittest
from math import cos, sin, pi, sqrt
from random import Random
from models.square_cover import record
from models.square_cover_noise import bounded_lift
from models.square_matching import dot, unit


def flat(d,t):
    m = d//2
    return (cos(pi*t)/sqrt(m),)*m + (sin(pi*t)/sqrt(m),)*m + (0.,)*(d-2*m)


class ScoreNoise(unittest.TestCase):
    def test_same_record_hides_reversal(self):
        for d in (8,9,16,33):
            for a in (1/16,1/100):
                base = record(flat(d,0),a)
                peak = max(abs(f-base[key]) for i in range(17)
                           for key,f in record(flat(d,i/16),a).items())
                self.assertGreater(peak,0)
                self.assertLessEqual(peak,a/d)
                self.assertAlmostEqual(dot(flat(d,0),flat(d,1)),-1)

    def test_recovery(self):
        rng = Random(42)
        for d in (2,8,17):
            a = 1/20
            eps = a/(5000*d)
            for u in (flat(d,.25),unit([rng.uniform(-1,1) for _ in range(d)])):
                scores = record(u,a)
                for sign in (-1,1,None):
                    noisy = {k:v+eps*(sign or rng.choice((-1,1))) for k,v in scores.items()}
                    self.assertGreaterEqual(abs(dot(u,bounded_lift(noisy,d,a,eps))),sqrt(15/16))
            with self.assertRaises(ValueError):
                bounded_lift(scores,d,a,2*eps)
