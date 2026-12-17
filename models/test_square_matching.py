from itertools import combinations
from math import comb, cos, hypot, pi, sin, sqrt
from random import Random
import unittest
from models.square_harmonics import pair
from models.square_matching import achieved, optimal, realize, unit, near_lock, dot


def matchings(vertices,size):
    if size==0:
        yield frozenset()
    elif len(vertices)>=2*size:
        i,*tail = vertices
        yield from matchings(tail,size)
        for j in tail:
            for rest in matchings([k for k in tail if k!=j],size-1):
                yield rest | {(i,j)}


class Matching(unittest.TestCase):
    def test_geometry(self):
        rng = Random(8)
        for d in (2,3,8,32):
            for _ in range(20):
                u,v = [unit([rng.gauss(0,1) for _ in range(d)]) for _ in range(2)]
                self.assertAlmostEqual(achieved(u,v),optimal(u,v),places=12)
        for k in range(1,40):
            a = k*pi/40
            self.assertAlmostEqual(achieved((1.,0.),(cos(a),sin(a))),pair(a))

    def test_extension_changes_only_one_score(self):
        n,s,delta = 8,2,.004
        rows = list(matchings(range(n),s))
        cols = {m:0 for m in matchings(range(n),s+1)}
        edges = list(combinations(range(n),2))
        def table(m):
            u = realize(n,m,delta)
            self.assertTrue(all(abs(hypot(*v)-1)<1e-12 for v in u))
            return {e:achieved(u[e[0]],u[e[1]]) for e in edges}
        full = {m:table(m) for m in cols}
        for m in rows:
            baseline = table(m)
            additions = 0
            for e in edges:
                larger = m|{e}
                if larger not in cols:
                    continue
                additions += 1
                cols[larger] += 1
                for edge in edges:
                    self.assertAlmostEqual(baseline[edge]-full[larger][edge],
                                           3*delta if edge==e else 0.)
            self.assertEqual(additions,comb(n-2*s,2))
        self.assertEqual(set(cols.values()),{s+1})

    def test_overlap_rejected(self):
        with self.assertRaises(ValueError):
            realize(5,[(0,1),(1,3)],.001)

    def test_in_a_shrinking_cone(self):
        for n in (4,9,30):
            for delta in (.00001,.001,pi/384):
                marked = {(0,1),(2,3)}
                u = near_lock(n,marked,delta)
                axis = [1/sqrt(n)]*n
                for v in u:
                    self.assertAlmostEqual(hypot(*v),1.)
                    self.assertGreaterEqual(dot(v,axis),sqrt(1-(64*delta)**2))
                for i,j in combinations(range(n),2):
                    excess = achieved(u[i],u[j])-pair(0.)
                    if (i,j) in marked:
                        self.assertAlmostEqual(excess,0.)
                    else:
                        self.assertTrue(3*delta<excess<6*delta)
