from fractions import Fraction as F
from itertools import combinations, product
import unittest
from atlas.uniform_history import bounds, update


class UniformHistory(unittest.TestCase):
    def test_integral_and_rounded(self):
        self.assertEqual(bounds(3,[F(1,3),F(1,4)]), (108,(9,12),108))
        self.assertEqual(bounds(1,[F(2,5),F(2,7)]), (9,(3,4),12))
        for m in range(1,25):
            self.assertEqual(bounds(m,[F(m,2*m+1)])[0],2*m+1)
            self.assertEqual(bounds(m,[F(1,3),F(1,4)])[0],12*m*m)

    def test_grid_ties_and_wrap(self):
        for m in (1,2,3):
            a = F(2,5)
            w = bounds(m,[a])[1][0]
            for history in product([F(i,2*w) for i in range(-2*w,2*w+1)], repeat=m):
                state = (0,)
                for angle in history:
                    state = update(state,[angle],[w])
                error = (sum(history)-F(state[0],w)+F(1,2))%1-F(1,2)
                self.assertLessEqual(abs(error), a/2)

    def test_short_arc_addition(self):
        # All nonempty pairs of subsets of a cyclic eight-point circle.
        n = 8
        sets = [s for k in range(1,n+1) for s in combinations(range(n),k)]
        def span(s):
            return min(max((x-y)%n for x in s) for y in s)
        sizes = {s:span(s) for s in sets}
        for s,t in product(sets,repeat=2):
            if max(sizes[s],sizes[t]) >= n//2:
                continue
            u = {(x+y)%n for x in s for y in t}
            if span(u) < n//2:
                self.assertEqual(span(u),sizes[s]+sizes[t])
        self.assertEqual(span({(x+y)%n for x,y in product((0,4),repeat=2)}),4)

    def test_invalid(self):
        for m,a in [(0,[.1]),(1,[]),(1,[.5]),(2,[0])]:
            with self.assertRaises(ValueError):
                bounds(m,a)
