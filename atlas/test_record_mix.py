from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import log
import unittest


def shift(x, e, g, q):
    a,b = e
    y = list(x)
    y[a] = (y[a]+g) % q
    y[b] = (y[b]-g) % q
    return tuple(y)


def mix(P, edges, q):
    for e in edges:
        out = Counter()
        for x,p in P.items():
            for g in range(q):
                out[shift(x,e,g,q)] += p*F(1,q)
        P = out
    return P


class RecordMix(unittest.TestCase):
    def test_all_four_cell_graphs(self):
        for mask in range(64):
            edges = [e for i,e in enumerate(combinations(range(4),2)) if mask >> i & 1]
            reached = {0}
            for _ in range(4):
                for e in edges:
                    if reached.intersection(e):
                        reached.update(e)
            for q in (2,3):
                x = (1,0,0,0)
                out = mix({x:1},edges,q)
                self.assertEqual(len(out)==q**3,len(reached)==4)
                self.assertEqual(out,mix({x:1},edges[::-1],q))
                if len(reached)==4:
                    self.assertTrue(all(sum(y)%q==1 and p==F(1,q**3) for y,p in out.items()))

    def test_law_and_minimum(self):
        for q in (2,3,4):
            states = list(product(range(q),repeat=3))
            N = len(states)
            P = {x:F(2*i,N*(N-1)) for i,x in enumerate(states)}
            law = Counter()
            for x,p in P.items():
                law[sum(x)%q] += p
            for edges in permutations([(0,1),(1,2),(1,1)]):
                out = mix(P,edges,q)
                self.assertEqual(out,{x:law[sum(x)%q]/q**2 for x in states})
                kl = lambda a: sum(p*log(len(a)*p) for p in a.values() if p)
                self.assertAlmostEqual(kl(out),kl(law))
                self.assertLess(kl(out),kl(P))

    def test_correlated_transfers(self):
        x = (0,0,0)
        edges = [(0,1),(1,2)]
        y = {shift(shift(x,edges[0],g,2),edges[1],g,2) for g in range(2)}
        self.assertEqual(y,{(0,0,0),(1,0,1)})
        self.assertEqual(len(mix({x:1},edges,2)),4)
