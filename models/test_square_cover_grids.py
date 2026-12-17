import unittest
from models.square_cover_grids import experiment, invisible


class GridTests(unittest.TestCase):
    def test_wrap_overlap_and_disjoint(self):
        def pair(x):
            return invisible([dict(a=.875,b=x),dict(a=1.125,b=x+.25)],1.)
        self.assertEqual(pair(.875),(.5625,.75))
        self.assertEqual(pair(0),(.5625,.625))
        self.assertEqual(pair(.25),(.5625,.5))
        self.assertEqual(invisible([{1:0},{1:1}],1.),(0.,0.))
        self.assertEqual(invisible([{1:3},{1:3}],1.),(1.,1.))

    def test_flat(self):
        for d in (8,9,16,32):
            ind, shared = experiment(d)
            self.assertLessEqual(ind,(599/600)**((d//2)**2))
            self.assertLess(ind,shared)

    def test_shared_certificate(self):
        from math import sqrt
        from models.square_cover import record
        from models.square_cover_certificate import covers, endpoints
        self.assertTrue(covers(64))
        self.assertFalse(covers(16))
        for d in (8,16,64):
            p = (1/sqrt(d//2),)*(d//2)+(0.,)*(d//2)
            for block,u in enumerate((p,p[::-1])):
                scores = record(u)
                labels = [(i,j) for j in range(d+2,2*d+2) for i in range(j)]
                bounds = list(endpoints(d,block))
                self.assertEqual(len(bounds),len(labels))
                for key,(lo,hi) in zip(labels,bounds):
                    self.assertAlmostEqual(float((lo+hi)/2),scores[key],delta=1e-13)
