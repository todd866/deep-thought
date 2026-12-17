from collections import Counter
from itertools import combinations,permutations,product
from math import cos,hypot,pi,sin,sqrt
from unittest import TestCase

from models.square_clique import classify,h,polygon,sensitivity_squared,upper
from models.square_theta import vertex_sensitivity_squared


class CliqueTest(TestCase):
    def test_signs(self):
        counts = Counter()
        for word in product((-1,1),repeat=12):
            signs = dict(zip(permutations(range(4),2),word))
            kind,order,s = classify(signs)
            counts[kind] += 1
            if kind=="conflict":
                self.assertEqual(signs[order[0],order[1]]*signs[order[1],order[0]]*
                    signs[order[1],order[2]]*signs[order[2],order[1]]*
                    signs[order[2],order[0]]*signs[order[0],order[2]],1)
                continue
            for i,j in combinations(order,2):
                self.assertEqual(s[i,j],-s[j,i])
                if kind=="ordered":
                    self.assertEqual(s[i,j],1)
            for i,j in product(order,repeat=2):
                neighbors = {k for k in order if k!=i and k!=j}
                if kind=="ordered":
                    neighbors = {k for k in neighbors if (order.index(k)-order.index(i))%2
                                 and (order.index(k)-order.index(j))%2}
                self.assertEqual(sum(s[i,k]*s[j,k] for k in neighbors),
                                 (2 if kind=="ordered" else 3)*int(i==j))
        self.assertEqual(counts,{"conflict":3584,"cyclic":128,"ordered":384})

    def test_margins(self):
        target = (polygon(4)-.5)*4/sqrt(2)
        self.assertLess((h(0)+2+3*h(sqrt(3)/2))/6,target)
        self.assertLess(h(sqrt(2/3))-1/128,target)
        self.assertLess(h(1/sqrt(3)),target)

    def test_calibration(self):
        for n in range(3,13):
            edges = [(i,j,1) for i,j in combinations(range(n),2)]
            self.assertEqual(vertex_sensitivity_squared(n,edges,n-1),sensitivity_squared(n))

    def test_polygon(self):
        for n in range(3,19):
            scores = []
            for i,j in combinations(range(n),2):
                u,v = i*pi/n,j*pi/n
                delta = (v-u-pi/2)/2
                # Each leaf shifts from its target center toward orthogonality.
                a,b = u,u+delta
                c,d = v,v-delta
                def length(sign):
                    return hypot(*(f(a)+f(b)+sign*(f(c)+f(d)) for f in (cos,sin)))/2
                scores.append(.5+(length(1)+length(-1))/8)
            self.assertAlmostEqual(sum(scores)/len(scores),polygon(n))
            self.assertLessEqual(polygon(n),upper(n)+1e-12)
