from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from unittest import TestCase

from models.square_gold import bounds, effects, mass, raw, value, SIGNS


class GoldTest(TestCase):
    def test_effects(self):
        for t in (F(3,5), F(61,100), F(1)):
            rows = list(effects(t))
            self.assertEqual(tuple(map(sum,zip(*(e[:3] for e in rows)))),(1,0,0))
            for p,z,u,_ in rows:
                self.assertTrue(0 < p <= F(1,2))
                self.assertEqual(p*p,z*z+u*u)

    def test_outcome_laws(self):
        for t,c in [(F(3,5),1),(F(61,100),F(49,50))]:
            score = 0
            for row,col in product(range(2),repeat=2):
                law = list(raw(row,col,t,c))
                self.assertEqual(len(law),16*(3-row)*(3-col))
                self.assertTrue(all(w>=0 for *_,w in law))
                self.assertEqual(sum(w for *_,w in law),1)
                for a,v in product(effects(1 if row else t), SIGNS):
                    self.assertEqual(sum(w for e,f,*_,w in law if (e,f)==(a,v)),a[0]/2)
                for b,xs in product(effects(1 if col else t),product(SIGNS,repeat=3)):
                    self.assertEqual(sum(w for _,_,e,f,_,w in law if (e,f)==(b,xs)),b[0]/8)
                score += sum(w for *_,win,w in law if win)
            self.assertEqual(2*score-4,value(t,1,t,1,c))
            self.assertGreater(score,3)
        self.assertEqual((14+value(F(3,5),1,F(3,5),1,1))/18,F(5014,5625))

    def test_ordered_signs(self):
        def best(a,b,r,s):
            return max(i*a*(k*r+l*s)+j*b*(k*r-l*s) for i,j,k,l in product(SIGNS,repeat=4))
        for a,b,r,s in ((F(1,3),F(2,3),F(4,5),1),(0,1,F(3,5),1)):
            direct = 2*best(*map(mass,(a,b,r,s))) + best(a,b,r,s)
            self.assertEqual(value(a,b,r,s,1),direct)

    def test_bracket(self):
        self.assertLess(bounds(F(975628233247,10**12))[1],2)
        self.assertGreater(bounds(F(975628233248,10**12))[0],2)
        for c in (F(19,20),F(49,50),F(1)):
            lo,hi = bounds(c)
            self.assertTrue(0 <= hi-lo < F(1,10**17))
            pairs = list(combinations_with_replacement([F(i,6) for i in range(7)],2))
            for (a,b),(r,s) in product(pairs,repeat=2):
                self.assertLessEqual(value(a,b,r,s,c),hi)
