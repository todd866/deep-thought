from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from unittest import TestCase

from models.square_blockflow import completion, SIGNS
from models.square_povm import X, Y, constraints, bernstein, halves, certify, certificate


def evaluate(rows, x, y):
    n, m = len(rows)-1, len(rows[0])-1
    def basis(t, i, d):
        return comb(d,i)*t**i*(1-t)**(d-i)
    return sum(c*basis(x,i,n)*basis(y,j,m)
               for i,row in enumerate(rows) for j,c in enumerate(row))


class PovmTest(TestCase):
    def test_certificate(self):
        self.assertEqual(certificate(), {s:(1, 1 if s == (-1,-1) else 4, 1, 1)
                                         for s in SIGNS})
        with self.assertRaises(ArithmeticError):
            certify(bernstein((X-1)*(X-1)-Y))

    def test_change_of_basis(self):
        x, y = F(3,7), F(5,11)
        for a,b in SIGNS:
            for poly, value in zip(constraints(a*X,b*X*Y), constraints(a*x,b*x*y)):
                rows = bernstein(poly)
                n, m = len(rows)-1, len(rows[0])-1
                self.assertEqual(evaluate(rows,x,y), value*factorial(n)*factorial(m))
                for i, half in enumerate(halves(rows)):
                    self.assertEqual(evaluate(half,x,y),
                                     2**m*evaluate(rows,x,(i+y)/2))

    def test_many_outcomes(self):
        three = [(F(3,8),1,0), (F(5,16),F(-3,5),F(4,5)),
                 (F(5,16),F(-3,5),F(-4,5))]
        four = [(F(1,4), F(3*a,5), F(4*b,5)) for a,b in SIGNS]
        for left, right, c in product((three, four), (three, four), (-1, F(2,5), 1)):
            d, t = [], []
            for (p,x,u),(q,y,v) in product(left, right):
                d.append([p*q*(1+x*i)*(1+y*j) for i,j in SIGNS])
                t.append(c*p*q*u*v)
            minus, plus = completion(d,t)
            for r, table in ((-1,minus),(1,plus)):
                for col in zip(*table):
                    self.assertEqual(sum(col),1)
                    self.assertGreaterEqual(min(col),0)
                for k,row in enumerate(table):
                    self.assertEqual(sum(row)/4, sum(d[k])/4+r*t[k])
            for a,b,w in zip(minus,plus,d):
                self.assertEqual([(i+j)/2 for i,j in zip(a,b)],w)
