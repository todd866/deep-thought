"""Check the continuous construction in unsigned local coordinates."""
from fractions import Fraction as F
from itertools import pairwise
import unittest

THIRD = F(1, 3)
QUARTER = F(1, 4)


def plans(n, r):
    z = [1, 0]*n

    def lift(q):
        return tuple(q*(THIRD-k) for k in z)

    yield lift(1)
    yield lift(r)
    for i in range(n):
        z[2*i] = 0
        yield lift(r)
        if i:
            z[2*i-1] = 1
            yield lift(r)
    z[-1] = 1
    yield lift(r)
    yield lift(1)


def peaks(n, a, b):
    base = n*(F(5*a, 9)+b)
    toll = 2*(b-a*THIRD)
    r = base/(base+toll)
    drag = error = 0
    for u, v in pairwise(plans(n, r)):
        # Drag is convex. Error is convex between successive rounding ties.
        times = {0, 1}
        for x, y in zip(u, v):
            # 1/3-x lies in [0,1] throughout this particular construction.
            if x != y:
                t = (-F(1, 6)-x)/(y-x)
                if 0 < t < 1:
                    times.add(t)
        for t in times:
            z = [x+t*(y-x) for x, y in zip(u, v)]
            drag = max(drag, sum(a*x*x+b*(x+2*y)**2
                                 for x, y in zip(z, z[1:]+z[:1])))
            error = max(error, sum((w-round(w))**2 for w in (THIRD-x for x in z)))
    return drag-base, error, QUARTER+toll**2/(a*(base+toll))


class Lift(unittest.TestCase):
    def test_rounding_breakpoints(self):
        for n in (2, 3, 6, 12):
            for a, b in ((1, 20), (1, 1), (5, 2), (299, 100)):
                extra, actual, bound = peaks(n, a, b)
                self.assertEqual(extra, 0)
                self.assertLessEqual(QUARTER, actual)
                self.assertLessEqual(actual, bound)

    def test_collective_slack(self):
        errors = [peaks(n, 1, 1)[1] for n in (4, 8, 16, 32)]
        self.assertTrue(all(x > y for x, y in pairwise(errors)))
