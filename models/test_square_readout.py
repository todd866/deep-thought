from itertools import combinations
from math import fsum, hypot, pi
from random import Random
import unittest
from models.square_bath import activation, scale
from models.square_decode import advance, stitch
from models.square_readout import measure, recover, stable_tree, quarter_tree


class Readout(unittest.TestCase):
    def test_tree(self):
        rng = Random(27)
        for n in range(3,33):
            raw = [rng.uniform(-.11,.11)*pi/n for _ in range(n)]
            x = tuple(a-fsum(raw)/n for a in raw)
            tree = stable_tree(n)
            self.assertEqual(len(tree),n-1)
            self.assertTrue(all(3*min(j-i,n-j+i)<=n for i,j in tree))
            for edges in (tree,[(i,i+1) for i in range(n-1)],combinations(range(n),2)):
                found = recover(n,measure(x,edges))
                self.assertLess(max(abs(a-b) for a,b in zip(x,found)),1e-11)

    def test_fixed_radius_despite_crossings(self):
        for n in (*range(16,129),257,1024,4097):
            tree = quarter_tree(n)
            self.assertEqual(len(set(tree)),n-1)
            for i,j in tree:
                gap = min(j-i,n-j+i)
                self.assertTrue(3*n <= 32*gap <= 13*n)
            x = tuple(((-1)**i if i<n-n%2 else 0)*pi/32 for i in range(n))
            if n>16:
                self.assertGreater(x[0],pi/n+x[1])
            found = recover(n,measure(x,tree))
            self.assertLess(max(abs(a-b) for a,b in zip(x,found)),1e-11)

    def test_all_cuts(self):
        for n in range(3,10):
            edges = list(combinations(range(n),2))
            for mask in range(1,1<<(n-1)):
                side = [(mask>>i)&1 for i in range(n)]
                x = tuple((s-sum(side)/n)*pi/(10*n) for s in side)
                plus,minus = measure(x,edges),measure(scale(-1,x),edges)
                readings = {e:p for e,p in plus.items()
                            if side[e[0]]==side[e[1]] or 2*(e[1]-e[0])==n}
                with self.assertRaisesRegex(ValueError,"disconnected"):
                    recover(n,readings)
                for edge,p in readings.items():
                    self.assertAlmostEqual(p,minus[edge],places=14)
                for a,b in zip(sorted(plus.values()),sorted(minus.values()),strict=True):
                    self.assertAlmostEqual(a,b,places=14)
                for i,j in edges:
                    if (i,j) not in readings:
                        self.assertGreater(abs(plus[i,j]-minus[i,j]),1e-8)
                self.assertAlmostEqual(fsum(plus.values()),fsum(minus.values()),places=12)

    def test_swapped_pulse_budgets(self):
        n = 8
        response = activation(tuple(i*pi/n for i in range(n)))
        zero = (0.,)*n
        x = tuple(.02*(int(i in (0,1,3))-3/n) for i in range(n))
        y = scale(-1,x)
        budgets = []
        for a,b in ((x,y),(y,x)):
            trace = (zero,a,zero,b,zero)
            state = stitch(trace,0,response)
            budgets.append(hypot(*(v for cell in state[1] for v in cell)))
            for expected in trace:
                self.assertLess(hypot(*(s-t for s,t in zip(state[0],expected))),1e-12)
                state = advance(state,response)
        self.assertAlmostEqual(*budgets,places=13)

class Radius(unittest.TestCase):
    def test_bottleneck(self):
        from math import gcd
        from models.square_readout import radius_tree
        for n in range(3,301):
            # Independent connectivity oracle using integer units of pi/(2n).
            gaps = sorted((min(2*k,n-2*k),k) for k in range(1,n//2+1))
            divisor = n
            while divisor != 1:
                margin,k = gaps.pop()
                divisor = gcd(divisor,k)
            for optimal in (True,False):
                edges = radius_tree(n,optimal=optimal)
                self.assertEqual(len(edges),n-1)
                actual = min(min(2*(j-i),abs(n-2*(j-i)),2*(n-j+i)) for i,j in edges)
                if optimal:
                    self.assertEqual(actual,margin)
                self.assertGreaterEqual(actual*4,n)
                radius = margin*pi/(4*n) if optimal else pi/16
                x = tuple(((-1)**i if i<n-n%2 else 0)*radius for i in range(n))
                y = recover(n,measure(x,edges))
                self.assertLess(max(abs(a-b) for a,b in zip(x,y)),1e-6)

    def test_eight_line_fold(self):
        from models.square_readout import radius_tree
        edges = radius_tree(8)
        for eps in (1e-3,1e-6):
            x = [pi/16,-pi/16]+[0.]*6
            b = [7*eps/8]+[-eps/8]*7
            left,right = [[u+s*v for u,v in zip(x,b)] for s in (1,-1)]
            self.assertNotEqual(left,right)
            self.assertLess(max(map(abs,left+right)),pi/16+eps)
            for edge in edges:
                self.assertAlmostEqual(measure(left,[edge])[edge],
                                       measure(right,[edge])[edge],places=14)
