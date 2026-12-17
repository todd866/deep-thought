from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_tilt import CUBE, PARITY, classify, counts, orbit, size


class TiltTest(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.yes, cls.no = classify()

    def test_certificates(self):
        seen = set()
        for indices in list(self.yes)+list(self.no):
            group = orbit(indices)
            self.assertTrue(group.isdisjoint(seen))
            seen.update(group)
        self.assertEqual(seen, set(range(65536)))
        for indices, sample in self.yes.items():
            if not size(indices):
                continue
            n = len(sample)
            self.assertTrue(n and set(sample) <= set(indices))
            self.assertTrue(all(sum(col) == 0 for col in zip(*(CUBE[j] for j in sample))))
            multiplicity = prod(sample.count(j)**sample.count(j) for j in set(sample))
            self.assertGreaterEqual(n**n, size(indices)**n*multiplicity)
        for indices, w in self.no.items():
            z = [(x*x-1)/(x*x+1) for x in w]
            u = [2*x/(x*x+1) for x in w]
            self.assertTrue(all(a*a+b*b == 1 for a,b in zip(z,u)))
            diag = sum(prod(1+r*t for r,t in zip(CUBE[j],z)) for j in indices)
            self.assertLess(diag, abs(sum(PARITY[j] for j in indices)*prod(u)))

    def test_count(self):
        self.assertEqual((len(self.yes),len(self.no)), (353,49))
        self.assertEqual(counts(self.yes), (58960,277924288))

    def test_linear_readouts(self):
        good = set().union(*(orbit(indices) for indices in self.yes))
        spaces = set()
        for a,b in product(range(1,16), repeat=2):
            if a == b:
                continue
            span = frozenset((0,a,b,a^b))
            spaces.add(span)
            bins = [0]*4
            for x in range(16):
                bins[2*((a&x).bit_count()%2)+(b&x).bit_count()%2] |= 1 << x
            self.assertEqual(all(m in good for m in bins),
                             15 not in span or span.isdisjoint({1,2,4,8}))
        self.assertEqual(len(spaces),35)

    def test_failure(self):
        # Report the first sign and total parity. Tilt the first axis only.
        for first, parity in product((-1,1), repeat=2):
            diag = (1+first*F(3,5))/4
            coefficient = parity*F(4,5)/4
            if first == -1:
                self.assertEqual(diag-abs(coefficient),-F(1,10))
