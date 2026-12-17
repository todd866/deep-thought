from fractions import Fraction as F
from math import cos, hypot, pi, sin, sqrt
from unittest import TestCase

from models.square_cue import IDEAL
from models.square_ring import deficit
from models.square_theta import solve, terminal_sensitivity_squared, vertex_sensitivity_squared


def graph(rows):
    edges = []
    n = 2
    for row in rows:
        path = [0]+list(range(n,n+len(row)-1))+[1]
        edges.extend(zip(path,path[1:],row))
        n += len(row)-1
    return n,edges


class ThetaTest(TestCase):
    def test_common_terminals(self):
        for rows in (((1,),(1,1),(1,1)), ((2,3),(1,4,2),(5,6,7,3),(2,3,4)),
                     ((2,),(3,4,1)), ((4,2),(1,1,1,1)), ((1,),(2,3),(1,4,2,7))):
            n,edges = graph(rows)
            k2 = terminal_sensitivity_squared(rows)
            for root in (0,1):
                self.assertEqual(k2,vertex_sensitivity_squared(n,edges,root))
            d,t,angles = solve(rows)
            if k2 == float('inf'):
                self.assertEqual(d,0)
            else:
                self.assertGreaterEqual(k2*d,sqrt(2)/32*(1-1/sqrt(2))-1e-12)
                self.assertLessEqual(k2*d,sqrt(2)*pi*pi/1024+1e-12)
            total = mass = balance = 0
            for row,ds in zip(rows,angles):
                sign = -1 if len(row)%2==0 else 1
                phase = 0.
                slopes = [w*sin(x/2) for w,x in zip(row,ds)]
                self.assertAlmostEqual(min(slopes),max(slopes))
                balance += slopes[0]*sign
                for w,x in zip(row,ds):
                    q = phase+pi/2-sign*x
                    # Average each center with the leaf read in the other cue.
                    a,b = phase,q-pi/2+sign*x/2
                    c,e = q,phase+pi/2-sign*x/2
                    def length(s):
                        return hypot(*(f(a)+f(b)+s*(f(c)+f(e)) for f in (cos,sin)))/2
                    total += w*(.5+(length(1)+length(-1))/8)
                    mass += w
                    phase = q
                self.assertAlmostEqual(sin(phase-t),0)
            self.assertAlmostEqual(balance,0)
            self.assertAlmostEqual(total/mass,IDEAL-d)

    def test_cycles(self):
        for n in range(3,12):
            w = list(range(1,n+1))
            self.assertAlmostEqual(solve((w[:1],w[1:]))[0],deficit(w))

    def test_bridge(self):
        eps = F(1,1000)
        edges = [(0,1,1),(1,2,1),(2,0,1),(2,3,eps)]
        self.assertEqual(vertex_sensitivity_squared(4,edges,3),(3+eps)*(F(3,4)+1/eps))

    def test_bad_input(self):
        for bad in ((),((1,),(1,)),((1,0),),((),)):
            with self.assertRaises(ValueError):
                solve(bad)

    def test_parity_cover(self):
        # All simple graphs on four labeled vertices with edge lengths
        # 0, 1/2 or 1 in units of a quarter turn, or no edge.
        from itertools import combinations,product
        checked = 0
        for choices in product((-1,0,1,2),repeat=6):
            edges = [(i,j,x) for (i,j),x in zip(combinations(range(4),2),choices) if x>=0]
            dist = [[0 if i==j else 99 for j in range(8)] for i in range(8)]
            for i,j,x in edges:
                for sign in (0,1):
                    a,b = 2*i+sign,2*j+1-sign
                    dist[a][b] = dist[b][a] = x
            for k in range(8):
                for row in dist:
                    prefix = row[k]
                    if prefix < 99:
                        for j,x in enumerate(dist[k]):
                            row[j] = min(row[j],prefix+x)
            if max(dist[0])==99 or any(dist[i][i+1]<2 for i in range(0,8,2)):
                continue
            z = [F(dist[i][1]-dist[i][0],2) for i in range(0,8,2)]
            self.assertGreaterEqual(z[0],1)
            self.assertTrue(all(abs(z[i]+z[j])<=x for i,j,x in edges))
            k2 = vertex_sensitivity_squared(4,[(i,j,1) for i,j,x in edges],0)
            self.assertGreaterEqual(k2*sum(x*x for i,j,x in edges),len(edges))
            checked += 1
        self.assertGreater(checked,500)
