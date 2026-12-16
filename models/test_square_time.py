"""Check maps in observation time independently of the counting formulas."""
from itertools import product
from fractions import Fraction as F
import unittest

if __package__:
    from .square_product import KINDS, KEYS, vertices, local, final, bob, early_targets
    from .square_path import first
    from .square_time import counts, prefix, project, transition
else:
    from square_product import KINDS, KEYS, vertices, local, final, bob, early_targets
    from square_path import first
    from square_time import counts, prefix, project, transition


class TimeTests(unittest.TestCase):
    def test_no_future_message_needed(self):
        for kinds in product(KINDS,repeat=2):
            for bits in product(range(2),repeat=4):
                full = vertices(kinds,(bits[:2],bits[2:]))
                for t in range(5):
                    self.assertEqual(prefix(kinds,bits[:t]),{x[:t] for x in full})

    def test_all_small_transitions(self):
        for m in range(3):
            for kinds in product(KINDS,repeat=m):
                v,c,h = counts(kinds)
                bits = (1,0)*m
                for t in KINDS:
                    run = kinds+(t,)
                    earlier = prefix(run,bits)
                    self.assertEqual(len(earlier),v)
                    for b in (0,1):
                        half = prefix(run,bits+(b,))
                        self.assertEqual(project(earlier,half)[:2],(h,h))
                        for u in (0,1):
                            full = prefix(run,bits+(b,u))
                            self.assertEqual(project(half,full),transition(kinds,t))

    def test_same_observed_prefix(self):
        bits = (0,0,0)
        a,b = ("square","path"),("square","split")
        early = prefix(a,bits)
        self.assertEqual(early,prefix(b,bits))
        self.assertEqual(project(early,prefix(a,bits+(0,))),(9,9,13))
        self.assertEqual(project(early,prefix(b,bits+(0,))),(9,6,10))

    def test_even_seed_conditioned_forecast(self):
        # Fix the hidden keys, earlier rows and realized message bits.
        # Average over the unobserved fourth row and both final questions.
        rows = tuple(product(range(3),repeat=2))
        for x,w in product(rows,KEYS):
            for key,_ in local("square",x,w):
                for i,k in product(range(3),KEYS):
                    for a,p in first(i,k):
                        forecasts = []
                        for t in ("path","split"):
                            kinds,keys = ("square",t),(key,k)
                            risk = F(0)
                            for j,b in product(range(3),range(2)):
                                y,z = (i,j),(a,b)
                                mass = dict(local(t,y,z)).get(k,0)
                                if not mass:
                                    continue
                                self.assertEqual(early_targets(t,k,z)[0],
                                                 early_targets("path",k,z)[0])
                                for r in range(3):
                                    for c,q in final(kinds,(x,y),(w,z),keys,r):
                                        if bob(kinds,keys,(w,z),c)==r:
                                            risk += mass*q/(27*p)
                            forecasts.append(risk)
                        self.assertEqual(forecasts[0],forecasts[1])
                        expected = F(2,27) if 2 not in x and p==1 else F(0)
                        self.assertEqual(forecasts[0],expected)

    def test_no_late_recovery(self):
        kinds = ("square","split","path")
        vs = [prefix(kinds,(0,)*t) for t in range(7)]
        self.assertEqual([project(vs[3],later)[1] for later in vs[3:]],[9,6,6,6])
        self.assertEqual([project(vs[4],later)[1] for later in vs[4:]],[10,10,10])
