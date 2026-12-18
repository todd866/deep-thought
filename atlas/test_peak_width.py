from itertools import product
import unittest
from atlas.late_query import fractions, run, schedule
from atlas.peak_width import floor_bound, packed, width, integer_floor, variance_floor, tolerance


class Width(unittest.TestCase):
    def test_slack_crossover(self):
        from fractions import Fraction
        for k in (1, 2, 3):
            for e in (Fraction(0), Fraction(1,16), Fraction(1,8), Fraction(1,4)):
                m = 8**k
                targets = [(k-e)/(k+1)]*(k+1)
                table = packed(m, targets, adapt=True)
                got, _ = fractions(m, table)
                self.assertTrue(all(x >= y for x,y in zip(got, targets)))
                self.assertLessEqual(max(map(sum, table)), k + (e < Fraction(1,8)))
                if 0 < e < Fraction(1,8):
                    self.assertLess(len(table), len(packed(m, targets)))

    def test_weighted_width(self):
        from fractions import Fraction
        from math import prod
        from atlas.peak_width import weighted_bounds
        from atlas.stream_reader import retention
        for m in (1, 4, 16, 64):
            for ds in [(Fraction(1,4*m), Fraction(1,4)),
                       (Fraction(1,8*m*m), Fraction(1,8*m), Fraction(1,2)),
                       (Fraction(1,100), Fraction(98,100))]:
                lower, grids = weighted_bounds(m, ds)
                self.assertTrue(1 <= lower <= prod(grids))
                for w, delta in zip(grids, ds):
                    self.assertGreaterEqual(retention(w)**m, 1-delta)
                self.assertEqual(weighted_bounds(m, ds[::-1]), (lower, grids[::-1]))
        self.assertGreater(weighted_bounds(1, [Fraction(1,10**40)])[0], 10**18)
        for ds in [(), (0,), (.5,.5), (-1, .1)]:
            with self.assertRaises(ValueError):
                weighted_bounds(1, ds)

    def test_witness(self):
        for targets,k in [((.4,.4),1),((.6,.6),2),((.1,.4,.6),2),((.9,.8,.7),3)]:
            for m in (2,10,100,10000):
                table = packed(m,targets)
                self.assertEqual(max(map(sum,table)), k)
                got,_ = fractions(m,table)
                self.assertTrue(all(x>=y for x,y in zip(got,targets)))
                self.assertLessEqual(width(table), 2**len(targets)*len(table)**k)
                self.assertLessEqual(floor_bound(m,targets,k),width(table))

    def test_boundary_schedule(self):
        for targets,k in [((.5,.5),1),((.1,.7,.2),1),((.6,.7,.7),2)]:
            for m in (5,100,1000):
                table = packed(m,targets)
                self.assertEqual(max(map(sum,table)),k+1)
                got,_ = fractions(m,table)
                self.assertTrue(all(a >= b for a,b in zip(got,targets)))
                self.assertGreaterEqual(width(table),integer_floor(m,len(targets),k))

    def test_approach_from_below(self):
        from math import ceil, sqrt, log
        prev = 0.
        for m in (1000, 10000, 100000):
            w = 2*ceil(sqrt(m*log(m))/2)
            rows = ((1,0),(0,1))*(w//2)
            (a,b), overlap = fractions(m, rows)
            self.assertEqual(a,b)
            self.assertEqual(overlap,0)
            self.assertLess(a,.5)
            self.assertGreater(a,prev)
            self.assertEqual(width(rows),2*w)
            prev = a

    def test_surplus_step(self):
        for d in range(2,8):
            for k in range(1,d):
                self.assertAlmostEqual(integer_floor(4000,d,k)/integer_floor(1000,d,k),
                                       2**(k+1))
                for h,w in product((1e-12,.001,.5,d-k),(1,10,200)):
                    t = tolerance(h,d,k,w)
                    self.assertLess(t,.5)
                    bound = w*(d*t)**(k/2)
                    if t < h/2:
                        bound *= (d*t/h)**.5
                    self.assertLessEqual(bound,.25+1e-12)
                    if h < .5*t:  # No nonnegative predecessor satisfies the drift.
                        continue
                    old = h-.5*t
                    self.assertGreaterEqual(h**(k/(k+1))-old**(k/(k+1))+1e-12,
                                            w**(-2/(k+1))/(16*d))


    def test_reachability(self):
        for target in ((.3,.3),(.65,.65)):
            rows = packed(2,target)
            w = len(rows)
            seen = {run(rows,[(x,0),y]) for x in range(w) for y in product(range(w),repeat=2)}
            self.assertEqual(len(seen),width(rows))

    def test_integer_scaling(self):
        for d in range(2,7):
            for k in range(1,d):
                exponent = k*(k+1)/(2*k+1)
                self.assertGreater(exponent,k/2)
                self.assertLess(exponent,(k+1)/2)
                ratio = variance_floor(4000,d,k)/variance_floor(400,d,k)
                self.assertAlmostEqual(ratio,10**exponent)
                for m in (4,9,16,1000):
                    w = variance_floor(m,d,k)
                    middle = m/(4*(d-k+1)**2*(2*w)**(2/k))
                    cap = 24*d*d*(2*w)**(2/(k+1))/(m//4)
                    self.assertAlmostEqual(middle/cap,1)

    def test_two_targets(self):
        for m in (1000,10000):
            shared = schedule(m,(.4,.4),align=True)
            separate = schedule(m,(.4,.4))
            self.assertEqual(fractions(m,shared)[0],fractions(m,separate)[0])
            self.assertEqual(width(shared),1+len(shared)**2)
            self.assertEqual(width(separate),1+2*len(shared))
