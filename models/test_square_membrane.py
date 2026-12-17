from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_frame import components, OUTCOMES
from models.square_flux import P
from models.square_membrane import affinity_upper, necessary, error_bound


class MembraneTest(TestCase):
    def test_budget(self):
        self.assertLess(affinity_upper(), F(958,1000))
        self.assertEqual(necessary(3,8,4), 2645842535)
        self.assertLess(error_bound(3,8,64), F(212,100000))
        p = 1-(1-P)**4
        sheet = 8*p/F(17,10)**7
        self.assertLess(16*sheet**8, (2*F(2,100000))**2)
        for r in range(1,5):
            self.assertGreater(necessary(3,8,r), 2*10**9)

    def test_shared_sign_contraction(self):
        rows = [components(o,1) for o in OUTCOMES]
        for r in range(1,4):
            value = 0
            for seq in product(rows, repeat=r):
                a = prod(q+b for q,b in seq)
                b = prod(q-b for q,b in seq)
                value += (a-b)**2/(2*(a+b))
            self.assertLessEqual(value, 1-(1-P)**r)

    def test_sheet_projection(self):
        # Each horizontal cell occurs in a fixed row of the previous surface test.
        # Index a face by its normal and base vertex on the periodic binary cube.
        def face(v,d):
            return 1 << (3*v+d)
        kernel = [0]
        pivots = {}
        for v,d in product(range(8),range(3)):
            i,j = sorted({0,1,2}-{d})
            b = face(v,i)^face(v^(1<<j),i)^face(v,j)^face(v^(1<<i),j)
            f = face(v,d)
            while b and b.bit_length() in pivots:
                t,g = pivots[b.bit_length()]
                b,f = b^t,f^g
            if b:
                pivots[b.bit_length()] = b,f
            else:
                kernel += [s^f for s in kernel]
        for s in kernel:
            if (s & (face(0,2)|face(4,2))).bit_count()%2:
                for row in (0,2):
                    # At a slice vertex count the four incident slice edges.
                    for v in (row,row+1,row+4,row+5):
                        edges = face(v,2)|face(v^1,2)|face(v,0)|face(v^4,0)
                        self.assertEqual((s & edges).bit_count()%2, 0)
                    self.assertEqual((s & (face(row,2)|face(row+4,2))).bit_count(), 1)

    def test_optimal_flip(self):
        # Enumerate all even bond sets on a 3x3 torus via four-face plaquettes
        # and both windings. Arbitrary scores are signed in favour of truth.
        def horiz(i,j):
            return 1 << (i%3+3*(j%3))
        def vert(i,j):
            return horiz(i,j) << 9
        cycles = {0}
        for i,j in product(range(3),repeat=2):
            q = horiz(i,j)^vert(i+1,j)^horiz(i,j+1)^vert(i,j)
            cycles |= {c^q for c in cycles}
        for loop in (sum(horiz(i,0) for i in range(3)),sum(vert(0,j) for j in range(3))):
            cycles |= {c^loop for c in cycles}
        self.assertEqual(len(cycles),1024)
        seam = sum(vert(i,2) for i in range(3))
        failures = 0
        for seed in range(32):
            cost = [((i+3)*(seed+5)%23)-9 for i in range(18)]
            def score(c):
                return sum(w for i,w in enumerate(cost) if c>>i&1)
            best = min(cycles,key=score)
            if (best & seam).bit_count()%2:
                failures += 1
                for c in cycles:
                    if c & best == c:
                        self.assertLessEqual(score(c), 0)
        self.assertGreater(failures,0)
