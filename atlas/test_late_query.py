from itertools import product
from math import cos, pi
import unittest
from atlas.late_query import schedule, run, fractions, retention


class LateQuery(unittest.TestCase):
    def test_union_bound_attained(self):
        for m in (2, 20, 1000, 10000):
            for targets in ((.3,.4),(.7,.8),(.6,.75,.8),(.2,.4,.7,.8)):
                masks = schedule(m, targets)
                gains, overlap = fractions(m,masks)
                self.assertTrue(all(a >= b for a,b in zip(gains,targets)))
                misses = sum(row.count(False) for row in masks)
                self.assertEqual(round(overlap*len(masks)),max(len(masks)-misses,0))
                self.assertGreaterEqual(overlap+1e-12, 1-sum(1-a for a in targets))

    def test_same_scores_different_joint_coverage(self):
        m = 1000
        a,b = [fractions(m,schedule(m,(.4,.4),align=x)) for x in (False, True)]
        self.assertEqual(a[0],b[0])
        self.assertEqual(a[1],0)
        self.assertGreater(b[1],.45)

    def test_integrated_decisions_and_joint_grid(self):
        m = 2
        masks = schedule(m,(.6,.55))
        w = len(masks)
        gain = [0.,0.]
        seen = set()
        for x in product(range(w),repeat=4):
            rows = [x[:2],x[2:]]
            state = run(masks,rows)
            if None not in state:
                seen.add(state)
            for i,s in enumerate(state):
                # Integrate the final uniform test angle and both within-bin errors.
                if s is not None:
                    diff = x[i]+x[i+2]-s
                    gain[i] += retention(w)**m*cos(2*pi*diff/w)/w**4
        self.assertEqual(len(seen), w*w)
        for got,want in zip(gain,fractions(m,masks)[0]):
            self.assertAlmostEqual(got,want)

    def test_reachable_torus(self):
        from atlas.torus_probe import joint_distances, persistent_ranks
        m = 12
        masks = schedule(m, (.60,.55))
        w = len(masks)
        self.assertEqual(w, 8)
        # Both active registers are driven to every possible final pair
        # using the last round, with the earlier digits held fixed.
        seed = next(i for i,mask in enumerate(masks) if all(mask))
        paths = [[(seed,0)]+[(0,0)]*(m-2)+[last] for last in product(range(w),repeat=2)]
        states = sorted({run(masks,path) for path in paths})
        self.assertEqual(len(states),w*w)
        tables = [[[1 if cos(2*pi*(s[j]+offset+.5)/w)>0 else -1
                    for offset in range(w)] for s in states] for j in range(2)]
        self.assertEqual(persistent_ranks(joint_distances(tables),.26,.42),(1,2,1))

    def test_boundary(self):
        p = [fractions(m,schedule(m,(.5,.5)))[1] for m in (1000,10000,100000)]
        self.assertGreater(p[0],p[1])
        self.assertGreater(p[1],p[2])
        self.assertGreater(p[2],0)
