import unittest
from itertools import combinations
from math import sqrt
from random import Random
from models.square_cover import configuration,local_lift,loop,record,transport
from models.square_matching import dot,optimal,unit


class Cover(unittest.TestCase):
    def test_switch_and_return(self):
        samples = [record(loop(i/24)) for i in range(49)]
        path = transport(samples,2)
        for i,v in enumerate(path):
            self.assertAlmostEqual(dot(v,loop(i/24)),1.)
        self.assertAlmostEqual(dot(path[0],path[24]),-1.)
        self.assertAlmostEqual(dot(path[0],path[48]),1.)
        for key in samples[0]:
            self.assertAlmostEqual(samples[0][key],samples[24][key],places=13)
        with self.assertRaises(ValueError):
            transport([samples[0],samples[12]],2)

    def test_probes(self):
        rng = Random(42)
        a = 1/20
        for d in (2,3,8,16):
            for u in [unit([rng.uniform(-1,1) for _ in range(d)]),
                      unit([1.]*d),unit([0.]*(d-1)+[1.])]:
                v = tuple(-x for x in u)
                x,y = configuration(u),configuration(v)
                for i,j in combinations(range(len(x)),2):
                    self.assertTrue(0<dot(x[i],x[j])<1)
                self.assertEqual(record(u),record(v))
                p,lift = local_lift(record(u),d)
                self.assertAlmostEqual(abs(dot(u,lift)),1.)
                self.assertGreater(abs(optimal(x[p+2],x[-1])-optimal(y[p+2],y[-1])),
                                   a/(200*sqrt(d)))
                if not u[0]:
                    for i in range(d-1):
                        self.assertEqual(optimal(x[i+2],x[-1]),optimal(y[i+2],y[-1]))
