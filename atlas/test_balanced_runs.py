from collections import Counter
from fractions import Fraction as F
from itertools import product, groupby, permutations
from math import log2, factorial
import unittest
from atlas.balanced_runs import classes, independent_entropy, trace, weight
from atlas.record_winding import vertex, CYCLE
from atlas.run_classes import counts


def key(path):
    return tuple((b,tuple(sorted(i for _,i in g))) for b,g in groupby(path,lambda x:x[0]))


class BalancedRuns(unittest.TestCase):
    def test_raw_schedules(self):
        for k in range(1,4):
            hist = Counter()
            fair = Counter()
            for s in product([-1,1],repeat=k):
                for orders in product(permutations(range(k)),repeat=3):
                    x = 0
                    path = list(trace(s,orders))
                    for b,j in path:
                        x |= 1<<(k*b+j)
                        self.assertIn(vertex(x,k),CYCLE)
                    self.assertEqual(x,(1<<(3*k))-1)
                    h = key(path)
                    hist[h] += weight(s)
                    fair[h] += weight(s,F(1,2))
            self.assertEqual(len(hist),classes(k))
            self.assertEqual(set(hist.values()),{1/classes(k)})
            self.assertAlmostEqual(-sum(float(p)*log2(p) for p in fair.values()),independent_entropy(k))

    def test_balanced_only(self):
        for k in (1,2,3):
            bank_words = set()
            def visit(x,w):
                if len(w)==3*k:
                    bank_words.add(w)
                    return
                sizes = [w.count(b) for b in range(3)]
                for b in range(3):
                    if sizes[b] == min(sizes):
                        y = x | (1<<(k*b+sizes[b]))
                        if vertex(y,k) in CYCLE:
                            visit(y,w+(b,))
            visit(0,())
            self.assertEqual(len(bank_words),2**k)

    def test_weights(self):
        for k in range(1,11):
            self.assertLessEqual(classes(k),sum(counts(k).values()))
            self.assertEqual(classes(k).denominator,1)
            for s in product([-1,1],repeat=k):
                path = trace(s,[range(k)]*3)
                multiplicity = 1
                for b,g in groupby(path,lambda x:x[0]):
                    multiplicity *= factorial(len(list(g)))
                self.assertEqual(multiplicity*weight(s),1/classes(k))
