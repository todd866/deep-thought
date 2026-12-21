"""A local exchange is invisible even with arbitrary preparations outside."""
import random
import unittest
from atlas.test_slip_feedback import trial
from atlas.test_slip_duplex import PREP


def layouts(m, r):
    def clock(j):
        return 1-(j//2)%2
    base = tuple(clock(j) for j in range(1, m+1))
    return base, base[:r-1]+(1-base[r-1],)+base[r:]


class Splice(unittest.TestCase):
    def test_unrestricted_outside(self):
        rng = random.Random(44)
        for m in range(2, 10):
            for r in range(1, m):
                a, b = layouts(m, r)
                for _ in range(20):
                    tail = tuple(rng.choice(PREP) if i//3+1 == r else rng.randrange(14)
                                 for i in range(3*m+1))
                    self.assertEqual(trial(a, tail), trial(b, tail))

    def test_disjoint_support(self):
        for m in range(2, 8):
            tail = (2,)*(3*m+1)
            for r in range(1, m):
                a, b = layouts(m, r)
                changed = {j for j in range(1, 3*m+2) if trial(a, tail, j) != trial(b, tail, j)}
                self.assertTrue(changed)
                self.assertLessEqual(changed, {3*r-2, 3*r-1, 3*r})
