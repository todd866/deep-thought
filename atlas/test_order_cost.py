"""Check all reachable states by lap and phase, preserving pulse correlations."""
from itertools import permutations, product
import unittest


def resolves(u, v, p, w, h, laps, start=0):
    seen = {}
    starts = {start}
    for j in range(laps):
        following = set()
        for a, x in product(range(h+1), starts):
            for t in range(p):
                if seen.setdefault((t,x), j) != j:
                    return False
                x = (v if a <= t < a+w else u)[x]
            following.add(x)
        starts = following
    return True


def commute(u, v):
    return all(u[v[x]] == v[u[x]] for x in range(len(u)))


class OrderCost(unittest.TestCase):
    def test_small_commuting_pairs(self):
        for size in range(1,6):
            for h in (1,2):
                best = max(1, size//(h+1))
                winners = 0
                for u,v in product(permutations(range(size)), repeat=2):
                    if commute(u,v):
                        self.assertFalse(resolves(u,v,60,h+1,h,best+1))
                        winners += resolves(u,v,60,h+1,h,best)
                self.assertGreater(winners,0)

    def test_equal_budget_comparison(self):
        u, v = (0,2,3,4,5,1), (1,0,3,2,5,4)
        self.assertFalse(commute(u,v))
        self.assertTrue(commute(u,tuple(v[i] for i in v)))
        self.assertTrue(resolves(u,v,420,2,1,4,1))
        self.assertTrue(resolves(tuple(range(8)),(1,2,3,4,5,6,7,0),420,2,1,4))

    def test_period_exception(self):
        cycle = (1,2,3,4,5,6,0)
        self.assertTrue(resolves(cycle,cycle,60,2,1,4))
        self.assertFalse(resolves(cycle,cycle,420,2,1,4))


if __name__ == '__main__':
    unittest.main()
