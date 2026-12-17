"""Independent Bellman and likelihood checks of the first-silence rule."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import unittest

from models.observer_horizon import error, fixed
from models.observer_prior import QUIET


@lru_cache(None)
def best(n, w, schedule=()):
    if n == 0:
        return sum(w)-max(w)
    return min(sum(best(n-1, tuple(x*(q if quiet else 12-q)
                                   for x, q in zip(w, QUIET[r])), schedule[1:])
                   for quiet in (False, True))
               for r in (schedule[:1] or QUIET))


class Horizon(unittest.TestCase):
    def test_bellman(self):
        for n in range(10):
            for a,b in product(range(4), repeat=2):
                w = (a,b,3)
                self.assertEqual(error(n, weights=w), F(best(n,w),sum(w)*12**n))
            for k in range(n+1):
                self.assertEqual(error(n,k), F(best(n,(1,1,1),(2,)*(n-k)+(3,)*k),3*12**n))

    def test_onset(self):
        self.assertEqual([fixed(n)[0]-error(n) for n in range(5)], [0,0,0,0,F(77,5184)])

    def test_bounds(self):
        for n in [*range(16),20,40,80,160]:
            adaptive = error(n)
            static, _ = fixed(n)
            self.assertGreaterEqual(18*static**2, F(3,4)**n)
            self.assertLessEqual(3*adaptive, F(5,6)**n+4*F(3,4)**n-3*F(2,3)**n)
            self.assertGreaterEqual(3*adaptive, F(5,6)**n)

    def test_counter(self):
        from models.observer_horizon import counter_error
        for n in range(1, 11):
            for w in product((1,2,5), repeat=3):
                a,b,c = w
                risk = counter_error(n,w)
                opt = F(best(n,w), sum(w)*12**n)
                self.assertGreaterEqual(risk, opt)
                if 2*a*F(4,5)**(n-1) <= b and risk*sum(w) <= c:
                    self.assertEqual(risk, opt)
            self.assertEqual(counter_error(n) == error(n), n >= 5)
