from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import unittest
from models.square_cover_pairs import bits, example, pair_miss


class Pairwise(unittest.TestCase):
    def test_joint_law(self):
        for k in range(2,7):
            rows = list(bits(k))
            n = 2**k-1
            for i,j in combinations(range(n),2):
                self.assertEqual(Counter((r[i],r[j]) for r in rows),
                                 {(a,b):2**(k-2) for a in range(2) for b in range(2)})
            self.assertEqual(Counter(map(sum,rows)),{0:1,2**(k-1):n})
            self.assertEqual(pair_miss([F(1,2)]*n),F(1,n+1))
            self.assertEqual(pair_miss([F(1,4)]*n),(1+n*F(1,2)**(2**(k-1)))/(n+1))

    def test_score_spans(self):
        independent, pairwise = example()
        self.assertGreaterEqual(pairwise,1/1024)
        self.assertGreater(pairwise,200000*independent)

    def test_reject(self):
        for spans in ([],[.1,.1],[.51]):
            with self.assertRaises(ValueError):
                pair_miss(spans)

    def test_every_proper_subset(self):
        from itertools import product
        from math import prod
        from models.square_cover_pairs import parity_miss
        for n in range(2,9):
            spans = [F(1+i%3,4) for i in range(n)]
            for odd in (False,True):
                rows = [r for r in product(range(2),repeat=n) if sum(r)%2==odd]
                for i in range(n):
                    self.assertEqual(len({r[:i]+r[i+1:] for r in rows}),2**(n-1))
                def miss(row):
                    return prod(max(0,min(1,2*(1-x)-b)) for b,x in zip(row,spans))
                self.assertEqual(sum(map(miss,rows))/len(rows),parity_miss(spans,odd))
                self.assertEqual(parity_miss([F(1,2)]*n,odd),F(int(not odd),2**(n-1)))
