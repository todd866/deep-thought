from fractions import Fraction as F
from itertools import product
from copy import deepcopy
import unittest

if __package__:
    from . import square_radius as radius
    from .test_square_intervals import bridge
else:
    import square_radius as radius
    from test_square_intervals import bridge


class RadiusTests(unittest.TestCase):
    def test_bridge(self):
        proof = radius.exact(bridge(0))
        self.assertEqual((proof["degree"], proof["ratio"]), (4, "25/16"))
        self.assertEqual(proof["critical"]["upper"].count(3), 2)
        self.assertTrue(radius.verify(bridge(0), proof))
        self.assertFalse(radius.verify(bridge(F(1,20)), proof))
        for field, value in (("degree",2), ("ratio","1"), ("critical",None),
                             ("critical",{"squares":{}}), ("squares",{})):
            edited = deepcopy(proof)
            edited[field] = value
            self.assertFalse(radius.verify(bridge(0), edited))
        self.assertIsNone(radius.exact(bridge(F(3,50)))["critical"])

    def test_all_small_squares(self):
        for bounds in product(((1,1),(1,2),(2,3),(3,3)), repeat=4):
            rows = [(i,j,*b) for (i,j),b in zip(("ab","bc","cd","da"),bounds)]
            a,b,c,d = bounds
            ratio = max(F(1), F(a[0]*c[0], b[1]*d[1]), F(b[0]*d[0], a[1]*c[1]))
            proof = radius.exact(rows)
            self.assertEqual(F(proof["ratio"])**2, ratio**proof["degree"])
            self.assertTrue(radius.verify(rows, proof))

    def test_degree_and_scale(self):
        for k in range(1,9):
            rows = [(str(i), str((i+1)%(2*k)), v, v)
                    for i,v in enumerate([2]+[1]*(2*k-1))]
            for scale in (F(1), F(7,11)):
                proof = radius.exact([(i,j,a*scale,b*scale) for i,j,a,b in rows])
                self.assertEqual((proof["ratio"], proof["degree"]), ("2", k))

    def test_sharp_degree_bound(self):
        for n in range(1,10):
            rows = [("0","0",1,1), (str(n-1),str(n-1),2,2)]
            rows.extend((str(i),str(i+1),1,1) for i in range(n-1))
            proof = radius.exact(rows)
            self.assertEqual((proof["ratio"],proof["degree"]), ("2",n))
            self.assertEqual(set(proof["critical"]["lower"]+proof["critical"]["upper"]),
                             set(range(n+1)))

    def test_disconnected_and_diagonal(self):
        self.assertTrue(radius.verify([], radius.exact([])))
        rows = bridge(0)+[("x","x",1,1),("x","x",3,3)]
        proof = radius.exact(rows)
        self.assertEqual((proof["degree"], proof["ratio"]), (1, "3"))
        self.assertTrue(radius.verify(rows, proof))
