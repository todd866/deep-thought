from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_intervals as audit
else:
    import square_intervals as audit


def bridge(e):
    return [[i,j,p*(1-e),p*(1+e)] for i,j in ("ab","bc","ca","cd","de","ef","fd")
            for p in (F(1,5) if i+j == "cd" else F(1,4),)]


class IntervalTests(unittest.TestCase):
    def test_bridge_changes_verdict(self):
        rows = bridge(F(1,20))
        bad = audit.solve(rows)
        self.assertTrue(audit.verify(rows, bad))
        self.assertEqual(bad["upper"].count(3), 2)
        for k in range(len(rows)):
            self.assertIn("squares", audit.solve(rows[:k]+rows[k+1:]))
        wider = bridge(F(3,50))
        self.assertIn("squares", audit.solve(wider))
        self.assertFalse(audit.verify(wider, bad))
        bad["upper"].pop()
        self.assertFalse(audit.verify(rows, bad))

    def test_square_all_small_intervals(self):
        for bounds in product(((1,1),(1,2),(2,3),(3,3)), repeat=4):
            rows = [(i,j,*b) for (i,j),b in zip(("ab","bc","cd","da"),bounds)]
            a,b,c,d = bounds
            feasible = a[0]*c[0] <= b[1]*d[1] and b[0]*d[0] <= a[1]*c[1]
            result = audit.solve(rows)
            self.assertEqual("squares" in result, feasible)
            self.assertTrue(audit.verify(rows, result))

    def test_duplicate_diagonal_and_disconnected(self):
        rows = [["a","a",2,2], ["a","b",1,1], ["c","d","0.3","1/3"]]
        good = audit.solve(rows)
        self.assertEqual(good["squares"]["b"], "1/2")
        good["squares"]["b"] = "-1/2"
        self.assertFalse(audit.verify(rows, good))
        rows.append(["d","c","1/2",1])
        self.assertIn("lower", audit.solve(rows))

    def test_threshold_receipts(self):
        rows = bridge(0)
        (lo,bad),(hi,good) = audit.threshold(rows, 23)
        self.assertTrue(audit.verify(audit.relax(rows, lo), bad))
        self.assertTrue(audit.verify(audit.relax(rows, hi), good))
        self.assertLessEqual(hi-lo, F(1,2**23))
        self.assertLess(4*(1+lo)**2, 5*(1-lo)**2)
        self.assertGreaterEqual(4*(1+hi)**2, 5*(1-hi)**2)
        self.assertIsNone(audit.threshold(bridge(F(3,50)))[0])

    def test_fail_closed(self):
        for lo,hi in ((0,1),(2,1),(0.1,1),(True,1)):
            with self.assertRaises(ValueError):
                audit.solve([["a","b",lo,hi]])
        self.assertFalse(audit.verify([], {"upper": [], "lower": []}))
        self.assertFalse(audit.verify([], {"upper": [-1], "lower": []}))
