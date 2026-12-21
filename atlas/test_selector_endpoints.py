"""Test the binary decision rule directly on complete noisy distributions."""
from itertools import combinations
from unittest import TestCase
from atlas.test_selector_horizon import distribution, pair_member, noise
from atlas.test_selector_ring import shift, words


def gap(models, n):
    p,q = [noise(distribution(m,n),n) for m in models]
    d = [a-b for a,b in zip(p,q)]
    return sum(map(abs,d)), 2*abs(sum(v for j,v in enumerate(d) if j%2 == j>>(n-1)))


class TestEndpoints(TestCase):
    def test_sharp_pairs(self):
        for t in range(1,7):
            for s in range(1,6):
                models = [pair_member(t,s,l) for l in (False, True)]
                l1, bit = gap(models,t+s+1)
                self.assertGreater(l1,0)
                self.assertEqual(l1,bit)

    def test_single_branch(self):
        for t in range(1,4):
            for S in combinations(range(2**(t+1)), 2**t+1):
                if len({w>>1 for w in S}) == 2**t:
                    self.assertEqual(sum((w^1) in S for w in S),2)

    def test_no_slack_exception(self):
        states = list(words(2))
        models = []
        for m in (1,2):
            step = {x: shift(x,m) for x in states}
            self.assertEqual(set(step.values()), set(states))
            models.append((step,{x:x[0] for x in states},dict.fromkeys(states,1)))
        self.assertEqual(gap(models,2),(0,0))
        l1,bit = gap(models,3)
        self.assertGreater(l1,0)
        self.assertEqual(bit,0)
