from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_rare import SIGNS, WORDS, alice, laws, scores


class RareTest(TestCase):
    def test_state(self):
        # On uniform sign parity +1, amplitudes are i^|w| times the sign character /4.
        signs = [s for s in product(SIGNS,repeat=4) if prod(s)==1]
        def phase(s,w):
            return 1j**sum(w)*prod(t for t,bit in zip(s,w) if bit)
        for x,y in product(WORDS,repeat=2):
            exact = sum(phase(s,x)*phase(s,y).conjugate() for s in signs)
            self.assertEqual(exact,8*((x==y)+(-1)**sum(x)*all(a!=b for a,b in zip(x,y))))

    def test_effects(self):
        for row in range(2):
            effects = list(alice(row))[::2]
            self.assertEqual(sum(p for p,*_ in effects),1)
            self.assertEqual(sum(p*z for p,z,*_ in effects),0)
            self.assertEqual(sum(p*u for p,z,u,*_ in effects),0)
            for p,z,u,*_ in effects:
                self.assertTrue(0 < p <= F(1,2))
                self.assertEqual(z*z+u*u,1)

    def test_all_outcomes(self):
        for row,col,law in laws():
            self.assertEqual(len(law), 64 if not row else 96)
            self.assertTrue(all(isinstance(p,F) and p>=0 for p in law.values()))
            self.assertEqual(sum(law.values()),1)
            for effect in alice(row):
                self.assertEqual(sum(p for (e,_,_),p in law.items() if e==effect),effect[0]/2)
            for word in product(SIGNS,repeat=4):
                self.assertEqual(sum(p for (_,w,_),p in law.items() if w==word),F(1,16))

    def test_score(self):
        self.assertEqual(scores(),[F(7,10),1,F(7,16),F(7,8)])
        self.assertEqual((sum(scores())+5)/9,F(641,720))
        for c in [0,F(73,74),1]:
            self.assertEqual(2*sum(scores(c))-4,F(7,40)+F(37,20)*c)
        self.assertEqual(sum(scores(F(73,74))),3)

    def test_tangent(self):
        # (5/8 + 7z/40)^2 - (3/5)^2 (1-z^2) = (25z+7)^2/1600
        for z in (F(-7,25),-1,0,1):
            line = F(5,8)+F(7,40)*z
            self.assertEqual(1600*(line**2-F(9,25)*(1-z*z)), (25*z+7)**2)
            self.assertGreaterEqual(line,F(1,2)+F(3,10)*z)
