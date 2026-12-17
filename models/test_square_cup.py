from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

from models.square_cup import move_to_column, negative, pair, rank, slips


class CupTest(TestCase):
    def test_phases(self):
        ring = lambda u: (F(0), u, F(1,2), F(3,4))
        law = Counter()
        for i in range(100):
            u = F(2*i+1,200)
            law[sum(slips(ring(u)))%2] += 1
        self.assertEqual(law, {0:50,1:50})
        self.assertEqual(sum(slips(ring(F(1,4))))%2, 1)

    def test_every_alternating_matrix(self):
        for n in range(1,5):
            edges = list(combinations(range(n),2))
            for coeff in product((0,1),repeat=len(edges)):
                rows = [0]*n
                for (i,j),b in zip(edges,coeff):
                    rows[i] |= b<<j
                    rows[j] |= b<<i
                outcomes = sum(pair(rows,x,y) for x in range(1<<n) for y in range(1<<n))
                self.assertEqual(F(outcomes,4**n),negative(rows))
                self.assertEqual(rank(rows)%2,0)
                self.assertTrue(all(pair(rows,x,x)==0 for x in range(1<<n)))
        self.assertEqual(negative([2,1]), F(3,8))

    def test_local_to_global(self):
        rows = [2,1]
        for x1,x2,y1,y2 in product(range(8),repeat=4):
            xs = [((x1>>i)&1)+2*((x2>>i)&1) for i in range(3)]
            ys = [((y1>>j)&1)+2*((y2>>j)&1) for j in range(3)]
            parity = sum(pair(rows,x,y) for x in xs for y in ys)%2
            self.assertEqual(parity, pair(rows,xs[0]^xs[1]^xs[2],ys[0]^ys[1]^ys[2]))

    def test_all_layers(self):
        for bits in range(512):
            layer = {divmod(i,3) for i in range(9) if bits>>i&1}
            reduced,moves = move_to_column(layer)
            self.assertEqual(reduced, {(0,0)} if len(layer)%2 else set())
            for a,b in moves:
                self.assertEqual(sum(abs(x-y) for x,y in zip(a,b)),1)
                layer.symmetric_difference_update((a,b))
            self.assertEqual(layer,reduced)

    def test_carry_changes(self):
        from models.square_cup import cup
        # Eight flat binary fields on a 2 by 2 torus per winding sector.
        # Fix the redundant vertex offset at the origin.
        def field(x,y,s):
            def g(i,j):
                return (s << 1) >> (2*(i%2)+j%2) & 1
            return [[(x*i ^ g(i,j) ^ g(i+1,j), y*j ^ g(i,j) ^ g(i,j+1))
                     for j in range(2)] for i in range(2)]
        fields = [(x,y,field(x,y,s)) for x,y,s in product(range(2),range(2),range(8))]
        for (x,y,a),(u,v,b) in product(fields,repeat=2):
            self.assertEqual(sum(map(sum,cup(a,b)))%2,(x*v)^(y*u))

    def test_adaptive_pair(self):
        for n in range(1,5):
            count = Counter()
            for xs in product(range(4),repeat=n):
                first = next((x for x in xs if x),None)
                for y in range(4):
                    count[None if first is None else pair([2,1],first,y)] += 1
            self.assertEqual(count[0],count[1])
            self.assertEqual(count[None],4)
