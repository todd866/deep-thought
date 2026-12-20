"""Exact turns for staggered crossings and the midpoint action identity."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_phase_action import bill, turns
from atlas.test_phase_slips import errors


def angle(n, c, j, t):
    return turns(n, j)*(t + c*min(t, 1-t)/2**max(n, j))


def crossing(c, j):
    return F(1, 2)/(1+c/(3*2**j))


class StaggeredTest(TestCase):
    def test_each_event_is_unique(self):
        for c in (F(1), F(1, 1000)):
            for n in (0, 4):
                times = [crossing(c, j) for j in range(n, n+24)]
                self.assertEqual(times, sorted(set(times)))
                self.assertLess(times[-1], F(1, 2))
                for j, t in enumerate(times, n):
                    bad = errors([angle(n, c, k, t) for k in range(n+25)])
                    self.assertEqual([k for k, d in bad.items() if d == F(1, 2)], [j])
                    self.assertTrue(all(k >= n for k in bad))

    def test_cost_and_stability_are_sharp(self):
        for c in (F(0), F(1, 20), F(1)):
            for n in (0, 3):
                for j in range(12):
                    end = turns(n, j)
                    mid = angle(n, c, j, F(1, 2))
                    excess = (2*mid-end)**2
                    exact = end**2*(1+(c/2**max(n, j))**2)
                    self.assertEqual(exact, end**2+excess)
                    for m in (7, 8):
                        cost = bill([(F(i, m), angle(n, c, j, F(i, m))) for i in range(m+1)])
                        self.assertLessEqual(cost, exact)
                        if m == 8:
                            self.assertEqual(cost, exact)

    def test_finite_resolution_merges_events(self):
        a, b = crossing(F(1), 100), crossing(F(1), 101)
        self.assertLess(a, b)
        self.assertEqual(float(a), float(b))
