"""Independent checks of the normalization and distinct-pair observation."""
from fractions import Fraction as F
from itertools import permutations
from math import cos, sin
import unittest


def stats(xs):
    n = len(xs)
    mean = sum(xs)/n
    var = sum((x-mean)**2 for x in xs)/n
    pair = sum((x-y)**2 for x, y in permutations(xs, 2))/(n*(n-1))
    return var, pair


class Replication(unittest.TestCase):
    def test_history_and_force(self):
        history = [[(.3, 2.), (.75, -1.)], [(-1., .5), (.8, 1.)]]
        layout = [(1,1), (0,-1), (1,-1), (0,-1), (1,1), (0,1)]
        copies = [[(b*a, b*v) for a,v in history[i]] for i,b in layout]
        def read(h):
            return sum(sin(a[0])*b[1]+a[1]*b[1] for a,b in h)/len(h)
        self.assertAlmostEqual(read(history), read(copies))
        for j in range(2):
            def force(h):
                c = 1+sum(cos(row[j][0]) for row in h)/len(h)
                return [-c*sin(row[j][0]) for row in h]
            for got,(i,b) in zip(force(copies), layout):
                self.assertAlmostEqual(got, b*force(history)[i])
        self.assertNotEqual(sum(h[0][1] for h in copies)/6, sum(h[0][1] for h in history)/2)

    def test_exact_size(self):
        xs = [F(-1), F(1,3), F(1,3), F(1)]
        for k in (1,2,7):
            n = k*len(xs)
            var, pair = stats(xs*k)
            self.assertEqual(var, stats(xs)[0])
            self.assertEqual(pair/(pair-2*var), n)
            self.assertEqual(pair-2*var, 2*var/(n-1))

    def test_equal_cosines(self):
        self.assertEqual(stats([F(1,2)]*5), (0,0))
