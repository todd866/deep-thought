"""Use rational timestamps so late bursts do not round to one instant."""
from cmath import exp
from fractions import Fraction as F
from math import pi, sin
from unittest import TestCase


def times(d):
    n = d + 9
    step = F(1, 8*(n+1)*2**n)
    for i in range(2*n+1):
        s = F(2**i, 4) if i else F(0)
        for r in range(n):
            yield s, r, 4**n+s+r*step


def signal(x, t):
    return sum((v*exp(1j*pi*float((t % (2*4**j))/4**j))).real
               for j, v in enumerate(x))


class ObservationHorizon(TestCase):
    def test_deadline_and_count(self):
        for d in (0, 2, 16, 32):
            n = d+9
            slots = [t for _, _, t in times(d)]
            self.assertEqual(len(slots), n*(2*n+1))
            self.assertEqual(sorted(set(slots)), slots)
            self.assertLessEqual(slots[-1], 524288*4**d)
            self.assertEqual(min(b-a for a, b in zip(slots, slots[1:])),
                             F(1, 8*(n+1)*2**n))
        self.assertEqual(float(slots[0]), float(slots[1]))

    def test_noise_hides_slow_mode(self):
        for d in (0, 5, 16, 32):
            for m in range(-32, 33):
                t = F(m*4**d, 32*1024)
                for sign in (-1, 1):
                    contribution = sign*2**-d*sin(pi*float(t/4**d))
                    self.assertLessEqual(abs(contribution), 2**(-d-8))

    def test_burst_accuracy(self):
        d = 5
        n = d+9
        x = [exp(1j*0.9*j)*2**-j for j in range(n+8)]
        for s, r, t in times(d):
            if r == 0:
                c = 0
                ideal = signal(x, s)+1
                returned = signal(x, 4**n+s)+1
            y = signal(x, t)+1
            self.assertLessEqual(abs(y-returned), 2**-n)
            y += (1 if c >= ideal else -1)*2**(-d-8)
            c += (1 if c < y else -1)*3*2**(-r-1)
            self.assertLessEqual(abs(c-ideal), 7*2**-n+3*2**(-r-1))
