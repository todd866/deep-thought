from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations, groupby
from math import sqrt
import unittest
from atlas.balanced_runs import trace,weight
from atlas.label_memory import bounds,transcript


def extract_trace(signs,orders):
    path = list(trace(signs,orders))
    runs = tuple((b,frozenset(i for _,i in g)) for b,g in groupby(path,lambda x:x[0]))
    actual = transcript(runs,len(signs))
    expected = tuple((int(a>0),int(b>0),tuple(sum(1<<i for i in row[:j+1])
                       for row in orders) if a==b else None)
                     for j,(a,b) in enumerate(zip(signs,signs[1:])) if j%2==0)
    return actual,expected


class LabelMemory(unittest.TestCase):
    def test_observable(self):
        for k in range(2,8):
            for signs in product([-1,1],repeat=k):
                orders = [tuple((i+j)%k for i in range(k)) for j in range(3)]
                self.assertEqual(*extract_trace(signs,orders))

    def test_two_layer_laws(self):
        target = defaultdict(F)
        model = defaultdict(F)
        for signs in product([-1,1],repeat=2):
            for orders in product(permutations(range(2)),repeat=3):
                z,expected = extract_trace(signs,orders)
                self.assertEqual(z,expected)
                target[z] += weight(signs)
                # State-dependent direction AND nonuniform label selection.
                p = F(1,5) if signs[0]>0 else F(4,5)
                q = F(1+sum(row[0] for row in orders),5)
                mass = F(1,2)*(q if signs[1]>0 else 1-q)
                for row in orders:
                    mass *= p if row[0] else 1-p
                model[z] += mass
        self.assertEqual(sum(model.values()),1)
        self.assertEqual(sum(target.values()),1)
        self.assertEqual({v for ((a,b,x),),v in target.items() if a==b},{F(1,24)})
        self.assertLessEqual(sum(sqrt(model[i]*target[i]) for i in target),224/225)

    def test_conditional_gap(self):
        for bias in [F(1,3), F(1,2), F(2,3)]:
            a,b = bias*F(2,3),(1-bias)*F(2,3)
            for x,y in product(range(21),repeat=2):
                c,d = F(x*y,400),F((20-x)*(20-y),400)
                self.assertLessEqual(sqrt(a*c)+sqrt(b*d)+sqrt((1-c-d)/3),224/225)

    def test_repeated_bound(self):
        self.assertEqual(bounds(1),(0,0))
        self.assertGreater(bounds(2100)[0],.99)
        self.assertGreater(bounds(2100)[1],13)
