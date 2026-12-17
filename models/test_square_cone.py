from itertools import combinations
from random import Random
import unittest
from models.square_cone import classify,dot,witness


class Cone(unittest.TestCase):
    def check(self,v):
        r,groups = classify(v)
        self.assertLessEqual(sum(len(g)-1 for g in groups),r)
        pairs = set(e for g in groups for e in combinations(g,2))
        self.assertLessEqual(len(pairs),r*(r+1)//2)
        for i,j in combinations(range(len(v)),2):
            w = witness(v,i,j)
            self.assertEqual(w is not None,(i,j) in pairs)
            if w is None:
                continue
            self.assertEqual(dot(v[i],v[i]),dot(w[i],w[i]))
            for a,b in combinations(range(len(v)),2):
                self.assertGreater(dot(w[a],w[b]),0)
                self.assertEqual(dot(w[a],w[b])!=dot(v[a],v[b]),(a,b)==(i,j))
        return r,groups

    def test_tight(self):
        for d in range(2,8):
            v = [[20+int(i==j) for j in range(d)] for i in range(d)]
            v.append([20]*d)
            self.assertEqual(self.check(v),(d,[list(range(d+1))]))

    def test_mixed(self):
        self.assertEqual(self.check([[10,0,0],[20,0,0],[10,1,0],[10,0,1]])[1],
                         [[0,1],[2,3]])
        rng = Random(41)
        for n in range(3,9):
            for d in range(1,6):
                v = [[30]+[rng.randrange(-1,2) for _ in range(d-1)] for _ in range(n)]
                self.check(v)

    def test_boundary(self):
        with self.assertRaises(ValueError):
            classify([[1,0],[1,1],[1,0]])
