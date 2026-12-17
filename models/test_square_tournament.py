from cmath import exp
from itertools import combinations, permutations, product
from math import pi, sin, sqrt
from unittest import TestCase

from models.square_clique import h,polygon


def determinant(rows,s):
    def term(p):
        count = sum(i>j for i,j in combinations(p,2))
        value = (-1)**count
        for i,j in zip(rows,p):
            value *= s.get((i,j),0)
        return value
    return sum(map(term,permutations(rows)))


class TournamentTest(TestCase):
    def test_minor_sums(self):
        ordered = 0
        for bits in product((-1,1),repeat=6):
            s = {(0,i):1 for i in range(1,5)}
            s.update(zip(combinations(range(1,5),2),bits))
            s.update({(j,i):-a for (i,j),a in s.items()})
            cyclic = any(s[i,j]==s[j,k]==s[k,i] for i,j,k in combinations(range(5),3))
            coeff = sum(determinant(rows,s) for rows in combinations(range(5),4))
            if cyclic:
                self.assertGreaterEqual(coeff,13)
            else:
                ordered += 1
                self.assertEqual(coeff,5)
        self.assertEqual(ordered,24)

    def test_five_bounds(self):
        target = (polygon(5)-.5)*4/sqrt(2)
        self.assertGreater(target,.9696)
        self.assertLess((h(0)+9*h(5/6))/10,.9663)
        self.assertLess(h(sqrt(5/8))-3/640,.9685)
        self.assertLess(h(sqrt(5+sqrt(12))/4),.9647)

    def test_weighted_modes(self):
        for n in range(3,65):
            a = [0]+[1/(8*sqrt((1+sin(pi*j/n))/2)) for j in range(1,n)]
            for k in range(1,n+1,2):
                v = [exp(1j*pi*k*j/n) for j in range(n)]
                ev = sum(x*y for x,y in zip(a,v))
                self.assertLess(abs(ev.real),1e-11)
                if k==1:
                    peak = abs(ev)
                else:
                    self.assertLess(abs(ev),peak)
                for i in {0,1,n//2,n-1}:
                    act = sum((1 if j>i else -1)*a[abs(j-i)]*v[j] for j in range(n))
                    self.assertLess(abs(act-ev*v[i]),1e-11)
