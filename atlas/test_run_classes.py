import unittest
from itertools import combinations,groupby
from collections import Counter
from math import factorial
from atlas.run_classes import counts,compile_reader
from atlas.record_winding import CYCLE,vertex,step


class RunClasses(unittest.TestCase):
    def test_register(self):
        for k in (1,2,3):
            labels,move = compile_reader(k)
            seen = {}
            def visit(x,path,reg,d):
                if len(path)==3*k:
                    key = tuple((b,sum(1<<i for i in group))
                                for b,group in groupby(path,key=lambda i:i//k))
                    self.assertEqual(labels[key],reg)
                    self.assertEqual(seen.setdefault(reg,d),d)
                    return
                for bit in range(3*k):
                    y = x|(1<<bit)
                    if y!=x and vertex(y,k) in CYCLE:
                        visit(y,path+[bit],move(x,bit,reg),d+step(vertex(x,k),vertex(y,k)))
            visit(0,[],0,0)
            self.assertEqual(Counter(seen.values()),counts(k))
            self.assertEqual(len(labels),len(seen))

    def test_every_square_and_reverse(self):
        k = 2
        labels,move = compile_reader(k)
        allowed = {i for i in range(64) if vertex(i,k) in CYCLE}
        for x in allowed:
            moves = [i for i in range(6) if x^(1<<i) in allowed]
            for s in labels.values():
                for i in moves:
                    self.assertEqual(move(x^(1<<i),i,move(x,i,s)),s)
                for i,j in combinations(moves,2):
                    if x^(1<<i)^(1<<j) in allowed:
                        self.assertEqual(move(x^(1<<i),j,move(x,i,s)),
                                         move(x^(1<<j),i,move(x,j,s)))

    def test_distribution(self):
        for k in range(1,11):
            dist = counts(k)
            self.assertEqual(dist[3*k],factorial(k)**3)
            self.assertEqual(dist,{-d:v for d,v in dist.items()})
            self.assertEqual(sorted(dist),list(range(-3*k,3*k+1,6)))
        self.assertEqual(sum(counts(5).values()),87869312)
