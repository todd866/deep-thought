"""Integrate polygons directly, then compare with the triangle-wave calculation."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from .phase_direction import bits, accuracy
else:
    from phase_direction import bits, accuracy


class PhaseDirectionTests(unittest.TestCase):
    def test_harmonics(self):
        for h in range(1, 15):
            law = bits(h)
            rho = F(2, h*h) if h%4 == 2 else F(0)
            self.assertEqual(sum(law.values()), 1)
            for a, b, c in product((-1, 1), repeat=3):
                self.assertEqual(law[a,b,c], (1+a*b*c*rho)/8, h)
            self.assertEqual(accuracy(law), F(1, 2)+rho/4)
            for i, j in combinations(range(3), 2):
                pairs = Counter()
                for w, p in law.items():
                    pairs[w[i], w[j]] += p
                self.assertEqual(pairs, Counter({w: F(1, 4) for w in product((-1, 1), repeat=2)}))

    def test_bit_errors(self):
        clean = bits(2)
        for r in (F(0), F(1, 10), F(1, 2), F(4, 5)):
            noisy = Counter()
            for w, p in clean.items():
                for y in product((-1, 1), repeat=3):
                    errors = sum(a != b for a, b in zip(w, y))
                    noisy[y] += p*r**errors*(1-r)**(3-errors)
            self.assertEqual(accuracy(noisy), F(1, 2)+abs(1-2*r)**3/8)

    def test_small_clock_control(self):
        # At k=2, d=0 the reversed triple is (x+2y, y, x).
        # Reflection of x in the first sensor does not change its bit.
        for n in (17, 31):
            def sign(x):
                return 1 if 4*min(x%n, (-x)%n) < n else -1
            laws = [Counter() for _ in range(2)]
            for x, y in product(range(n), repeat=2):
                laws[0][sign(x), sign(2*y), sign(2*y-x)] += 1
                laws[1][sign(x+2*y), sign(2*y), sign(x)] += 1
            self.assertEqual(*laws)
