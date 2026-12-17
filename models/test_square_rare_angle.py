from fractions import Fraction as F
from unittest import TestCase

from models.square_rare_angle import maximizing_interval, probability, response, score_bounds


class RareAngleTest(TestCase):
    def test_threshold(self):
        self.assertLess(score_bounds(F(986171291379,10**12))[1],2)
        self.assertGreater(score_bounds(F(986171291380,10**12))[0],2)
        self.assertLess(score_bounds(F(49,50))[1],2)

    def test_exact_examples(self):
        self.assertEqual(probability(response(F(1,2),1)), F(641,720))
        self.assertEqual(probability(response(F(5,11),1)), F(141553,158994))
        lo, hi = map(probability,score_bounds(1))
        self.assertGreater(lo,F(141553,158994))
        self.assertLess(hi-lo,F(1,10**18))
        self.assertGreater(lo,F(890304046,10**9))
        self.assertLess(hi,F(890304060,10**9))

    def test_angles(self):
        for j in range(21):
            c = 1-F(j,1000)
            l,r = maximizing_interval(c)
            for q in (l,r):
                deriv = c-(1+c)*q-c*q**3
                self.assertEqual(deriv > 0,q == l)
            lower,upper = score_bounds(c)
            self.assertLessEqual(lower,upper)
            for k in range(101):
                self.assertLessEqual(response(F(k,100),c),upper)

    def test_constructed_response(self):
        for q in (F(5,11),F(1,2),F(9,20)):
            for c in (F(49,50), F(1)):
                a = 1/(1+q*q)
                b = c*(1-q*a)
                r = b/a
                p = (1-r*r)/2
                self.assertEqual(p*p+r*r,(1-p)**2)
                self.assertEqual(response(q,c),c*(1+q*a)+p*a+r*b)

    def test_direct_counts(self):
        from models.square_rare import SIGNS, alice, bob, born
        for q,c in ((F(5,11),F(1)), (F(451,1000),F(986172,10**6))):
            axis = ((1-q*q)/(1+q*q),2*q/(1+q*q))
            r = c*(1-q+q*q)
            p = (1-r*r)/2
            rare = [(p,1,0,v,1) for v in SIGNS]
            rare.extend(((1-p)/2,-p/(1-p),s*r/(1-p),v,-s*v)
                        for s in SIGNS for v in SIGNS)
            wins = 0
            for row, effects in enumerate((list(alice(0)),rare)):
                for col in range(2):
                    mass = 0
                    for e in effects:
                        for reading, reply in bob(col):
                            weight = born(e,reading,col,c,axis)
                            self.assertGreaterEqual(weight,0)
                            mass += weight
                            if e[-1]*reply == (-1)**(row*col):
                                wins += weight
                    self.assertEqual(mass,1)
            self.assertGreater(wins,3)
            self.assertEqual(2*wins-4,response(q,c))
