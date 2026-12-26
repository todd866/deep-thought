from fractions import Fraction as F
from itertools import product
from math import prod
import unittest
from atlas.phase_run import generator, overlap


def legal(m, turns, init, kernel):
    masses = []
    for start in range(m):
        p = init
        for i in range(1+turns*m):
            q = [F(0)]*len(kernel)
            for w, row in zip(p, kernel):
                for z, t, h in row:
                    if z == (start+i) % m:
                        q[t] += w*h
            p = q
        masses.append(sum(p))
    return masses


class PhaseRun(unittest.TestCase):
    def test_realisation(self):
        for m in range(1, 14):
            for r in range(1, m+1):
                init, kernel = generator(m, r)
                after = [F(0)]*r
                for w, row in zip(init, kernel):
                    for _, t, h in row:
                        after[t] += w*h
                self.assertEqual(after, init)
                for turns in (1, 2, 3):
                    self.assertEqual(legal(m, turns, init, kernel), [overlap(m,r,turns)/m]*m)

    def test_all_assignments(self):
        for m in range(2, 9):
            for r in range(1, min(4,m)+1):
                best = min(prod(g.count(i)**g.count(i) for i in range(r))
                           for g in product(range(r), repeat=m))
                self.assertEqual(overlap(m,r), F(1, best))

    def test_all_small_kernels(self):
        # Two states, three labels. Every row is the average of two point masses.
        edges = list(product(range(3), range(2)))
        rows = [[(*a,F(1,2)), (*b,F(1,2))] for i,a in enumerate(edges) for b in edges[i:]]
        for kernel in product(rows, repeat=2):
            for init in ([1,0], [0,1]):
                self.assertLessEqual(sum(legal(3,1,init,kernel)), overlap(3,2))

    def test_threshold(self):
        self.assertEqual(overlap(1024,1023), F(1,4))
        self.assertEqual(overlap(1024,1023,10), F(1,1048576))
        self.assertEqual(overlap(1024,1022), F(1,16))
