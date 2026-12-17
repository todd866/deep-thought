"""Direct integration of all four-readout transcripts with a circular quadrature."""
from cmath import exp, phase
from itertools import product
from math import cos, sin, pi, sqrt, prod
import unittest

ANSWERS = tuple(product((1, -1), repeat=2))


def schedule(word, hidden, adaptive):
    angles, times = [], []
    for j, (x, y) in enumerate(word):
        # Nominal first axis has x=1, y=-1.
        if not adaptive:
            advance = pi/4 if not hidden and not j else 0
        else:
            running = sum(exp(-2j*a) for a in angles)
            if j < 3:
                nominal = -(phase(running)+pi/2)/2 if j else 0
            else:
                vector = exp(1j*sum(angles))*running
                if hidden:
                    parity = prod(-a*b for a, b in word[:3])
                    nominal = phase(vector) + (pi/2 if parity < 0 else 0)
                else:
                    nominal = phase(vector)+pi/4
            advance = pi/4-nominal
        times.append(advance)
        angles.append(phase(complex(x, -y))-advance)
    return times, angles


def probability(word, times, hidden, burst):
    # Products have Fourier degree at most four. Eight equally spaced points
    # integrate every term here, up to floating-point roundoff.
    radii = (0, 1) if burst else (sqrt(.5),)
    signs = (1, -1) if hidden else (1,)
    total = 0
    for r, s, k in product(radii, signs, range(8)):
        p = 1
        for (x, y), t in zip(word, times, strict=True):
            a = k*pi/4+t
            p *= (1+s*x*(1+r*cos(a))/5-y*(1+r*sin(a))/5)/4
        total += p
    return total/(8*len(signs)*len(radii))


class Compass(unittest.TestCase):
    def test_decision(self):
        for hidden, adaptive in product((False, True), repeat=2):
            mass = [0, 0]
            value = 0
            for word in product(ANSWERS, repeat=4):
                times, angles = schedule(word, hidden, adaptive)
                p, q = [probability(word, times, hidden, b) for b in (False, True)]
                mass[0] += p
                mass[1] += q
                value += max(p, q)/2
                if hidden and prod(-x*y for x, y in word) < 0:
                    self.assertAlmostEqual(p, q, places=14)
                if adaptive:
                    self.assertAlmostEqual(abs(sum(exp(-2j*a) for a in angles[:3])), sqrt(3))
            for total in mass:
                self.assertAlmostEqual(total, 1, places=12)
            bonus = (sqrt(3)/40000 if adaptive else 3/80000)
            self.assertAlmostEqual(value, .5+bonus*(1 if hidden else sqrt(2)), places=12)

    def test_axis_classes(self):
        for parity in (0, 1):
            classes = []
            for bits in product((0, 1), repeat=4):
                if sum(bits) % 2 != parity:
                    continue
                shifts = [2*(bits[0]+bits[j])-sum(bits) for j in (1, 2, 3)]
                signs = [(-1)**((s-parity)//2) for s in shifts]
                classes.append((signs[0]*signs[1], signs[0]*signs[2]))
            for key in product((-1, 1), repeat=2):
                self.assertEqual(classes.count(key), 2)

    def test_block_bound(self):
        from fractions import Fraction as F
        inverse = sum(1/F(5+x-y, 20) for x, y in ANSWERS)
        self.assertEqual(inverse, F(368, 21))
        eta = 2*F(3, 1280000)**2 * inverse**4
        # log(2) = 2 atanh(1/3), and log(1+eta) < eta.
        log_two_lower = 2*sum(F(1, (2*k+1)*3**(2*k+1)) for k in range(10))
        self.assertLess(669050*eta, log_two_lower)
