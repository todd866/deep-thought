"""Three different graphs at one game optimum."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from .square_path import KEYS, audit, edges, law, targets, answers
    from .square_fibers import risks
else:
    from square_path import KEYS, audit, edges, law, targets, answers
    from square_fibers import risks


def degrees(vs):
    es = edges(vs)
    return tuple(sorted(sum(v in e for e in es) for v in vs))


class PathTests(unittest.TestCase):
    def test_three_optima(self):
        square = {(w,x):p for (x,w),p in risks(3).items()}
        for risk,shape in [(square,(2,2,2,2)),(audit(),(1,1,2,2)),(audit(True),(0,1,1,2))]:
            self.assertEqual(sum(risk.values())/36,F(4,81))
            self.assertEqual(set(risk.values()),{F(1,9)})
            for w in KEYS:
                self.assertEqual(degrees([x for a,x in risk if a==w]),shape)

    def test_shapes_from_forcing_constraints(self):
        shapes = Counter()
        for vs in combinations(product(range(3),repeat=2),4):
            rows = [tuple(j for i,j in vs if i==r) for r in range(3)]
            if max(map(len,rows))>2:
                continue
            singles = [r[0] for r in rows if len(r)==1]
            if len(set(singles))==len(singles):
                shapes[degrees(vs)] += 1
        self.assertEqual(shapes,{(2,2,2,2):9,(1,1,2,2):36,(0,1,1,2):36})

    def test_sequential_information(self):
        for split in (False,True):
            saved = {}
            for x in product(range(3),repeat=3):
                records = list(law(x,split))
                self.assertEqual(sum(p for _,_,_,p in records),1)
                for key in KEYS:
                    for t in (1,2):
                        dist = Counter()
                        for k,w,_,p in records:
                            if k==key:
                                dist[w[:t]] += 4*p
                        self.assertEqual(sum(dist.values()),1)
                        self.assertEqual(saved.setdefault((key,t,x[:t]),dist),dist)
                    for w in product((0,1),repeat=3):
                        ts = targets(key,*w,split)
                        for t,j in product(range(3),repeat=2):
                            _,b = answers(x[t],j,ts[t])
                            self.assertEqual(saved.setdefault((key,w[:t+1],j),b),b)
