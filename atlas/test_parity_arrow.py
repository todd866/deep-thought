from fractions import Fraction as F
from itertools import combinations
import unittest
from atlas.parity_arrow import moment, law, first_tv, SIGNS, split_rank
from atlas.record_rank import margin


class ParityArrow(unittest.TestCase):
    def test_clips(self):
        for m,p in [(2,0),(2,F(1,5)),(3,F(1,2)),(3,F(1,8))]:
            table = law(m,4*m,p)
            for n in (4*m,4*m-1):
                self.assertEqual(sum(table.values()),1)
                tv = sum(abs(x-table[w[::-1]]) for w,x in table.items())/2
                self.assertEqual(tv, first_tv(m,p) if n==4*m else 0)
                table = {w[:-1]:v+table[w[:-1]+(-1,)] for w,v in table.items() if w[-1]==1}

    def test_subsets(self):
        for m in (2,3):
            for k in range(3*m):
                for xs in combinations(range(4*m),k):
                    self.assertEqual(moment(m,xs), moment(m,[-x for x in xs]))
        for m in range(2,11):
            xs = [i*m+j for i in (0,1,3) for j in range(m)]
            self.assertEqual(moment(m,xs,F(1,10)),first_tv(m,F(1,10)))
            self.assertEqual(moment(m,[-x for x in xs],F(1,10)),-first_tv(m,F(1,10)))

    def test_phase_and_direction(self):
        self.assertEqual(len({SIGNS[i:]+SIGNS[:i] for i in range(6)}),6)
        self.assertEqual(min(sum(SIGNS[i]!=SIGNS[(j-i)%6] for i in range(6))
                             for j in range(6)),2)
        for m in (2,5,9):
            for p in (F(0), F(1,10), F(1,2)):
                rho = (1-2*p)**m
                rank = 6
                for s in SIGNS:
                    mat = [[(1+s*rho*a*b)/4 for b in (1,-1)] for a in (1,-1)]
                    rank += (m-1)*(1+int(margin(mat)>0))
                self.assertEqual(rank if rho else 1, split_rank(m,p))
