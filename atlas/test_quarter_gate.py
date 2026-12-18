from fractions import Fraction as F
from itertools import product, permutations
from math import sqrt
import unittest
from atlas.quarter_gate import contract, determinant, scalar_cap


class Quarter(unittest.TestCase):
    def test_grid(self):
        rows = [(F(i,3),F(j,3),F(3-i-j,3)) for i in range(4) for j in range(4-i)]
        endpoints = set()
        for a in product(rows, repeat=3):
            if abs(determinant(a)) > F(1,4):
                endpoints.add(contract(a))
        self.assertEqual(endpoints,set(permutations(range(3))))

    def test_boundary(self):
        for k in range(21):
            t = F(k,20)
            a = [[1-t,t,0],[0,1-t,t],[t,0,1-t]]
            self.assertEqual(determinant(a), F(1,4)+3*(t-F(1,2))**2)
            if k == 10:
                with self.assertRaises(ValueError):
                    contract(a)
            else:
                self.assertEqual(contract(a),(0,1,2) if k < 10 else (1,2,0))

    def test_large_permutation_components(self):
        for n in range(4,9):
            a = [[F(9,10)*int(j == (i+1)%n)+F(1,10*n)
                  for j in range(n)] for i in range(n)]
            self.assertEqual(contract(a),tuple((i+1)%n for i in range(n)))

    def test_scalar_separate_from_block(self):
        from atlas.suffix_loss import scalar_limits, limits
        self.assertEqual(scalar_limits(4,4),(1/4096,1/32))
        self.assertGreater(limits(4,4)[1],1/32)
        for m in range(1,10):
            self.assertEqual(scalar_limits(1,m),(2**(-m),)*2)
            for d in range(2,45):
                lo,hi = scalar_limits(d,m)
                self.assertLessEqual(lo,hi)

    def test_bound(self):
        self.assertEqual(scalar_cap(4,4),1/32)
        for d in range(1,10):
            self.assertAlmostEqual(scalar_cap(d,2),1/(4*sqrt(d)))

    def test_substochastic_completion(self):
        rows = [(F(i,2),F(j,2),F(k,2)) for i,j,k in product(range(3),repeat=3)
                if i+j+k <= 2]
        seen = set()
        for a in product(rows,repeat=3):
            full = [(*r,1-sum(r)) for r in a]+[(0,0,0,1)]
            det = abs(determinant(a))
            self.assertEqual(determinant(a),determinant(full))
            for r,s in permutations(a,2):
                self.assertLessEqual(det,max(r)*max(s))
            if det > F(1,4):
                end = contract(a,allow_loss=True)
                self.assertEqual(contract(full),end+(3,))
                seen.add(end)
        self.assertEqual(seen,set(permutations(range(3))))

    def test_majority_equality(self):
        for perm in permutations(range(3)):
            a = [[row[i] for i in perm] for row in
                 ((F(1,2),0,0),(0,F(4,5),F(1,5)),(0,0,1))]
            self.assertEqual(abs(determinant(a)),F(2,5))
            self.assertEqual(max(a[1]),2*abs(determinant(a)))
            self.assertEqual(contract(a,allow_loss=True),tuple(perm.index(i) for i in range(3)))
            with self.assertRaises(ValueError):
                contract(a)
        with self.assertRaises(ValueError):
            contract([[1,1],[0,1]],allow_loss=True)
