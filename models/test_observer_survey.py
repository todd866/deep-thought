import unittest
from math import pi, cos, sin, log
from random import Random

from observer_tube import witness
from observer_survey import detect, schedule


def sustained(t):
    (z,w), _ = witness(8, .25, 8*t)
    c = 2*z*w.conjugate()
    return c.real, c.imag, abs(z)**2-abs(w)**2


def burst(t):
    angle = 2*pi*min(1, max(0, (8*t-3)))
    return sin(angle), 0, cos(angle)


class Survey(unittest.TestCase):
    def test_budget(self):
        for length in (pi, 4, 8*pi, 100, 1024):
            for height in (False, True):
                for sigma in (0, .01, .5, 10):
                    plan = list(schedule(length, sigma, height))
                    k = sum(n*m for n,m,_ in plan)
                    self.assertLess(k, 4*length + 128*log(128)*sigma**2*length**(4 if height else 2))
                    for i in range(101):
                        d = 2*i/100
                        self.assertLessEqual(length*d, 1+sum(n for n,_,tau in plan if d >= tau))

    def test_seeded_controls(self):
        for height in (False, True):
            for i, path in enumerate((lambda t: (0,0,1), burst, sustained)):
                rng = Random(100+i)
                hits = sum(detect(8*pi, .2, path, rng, height) for _ in range(120))
                self.assertTrue(hits >= 80 if i else hits <= 40)


if __name__ == "__main__":
    unittest.main()
