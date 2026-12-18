from fractions import Fraction as F
from itertools import product
import unittest
from atlas.persistent_flag import asymptotic_cost, decode, entropy_split
from atlas.stream_cost import witness


class Flag(unittest.TestCase):
    def test_all_short_chains(self):
        count = 0
        for a,b,c,d in product((F(0), F(1,4), F(1,2), F(3,4), F(1)),repeat=4):
            kernels = [[(p,1-p),(q,1-q)] for p,q in [(a,b),(c,d)]*2]
            first, wrong, end = decode(kernels,1,4)
            for i, mass in first.items():
                self.assertLessEqual(mass, 2*wrong[i])
            self.assertLessEqual(sum(wrong.values()), end)
            self.assertLessEqual(sum(first.values()), 2*end)
            count += bool(first)
            path, state, shared = entropy_split(kernels)
            self.assertAlmostEqual(path+shared, state)
        self.assertGreater(count, 0)

    def test_scrambled_states(self):
        # Two active labels and one idle label, rotating by a step each time.
        kernels = [[(F(1,4),F(1,4),F(1,2))]]
        for i in range(7):
            rows = []
            for s in range(3):
                idle = (s-i)%3 == 2
                rows.append(tuple(F(int(idle)) if (t-i-1)%3 == 2 else
                                  F(int(not idle),2) for t in range(3)))
            kernels.append(rows)
        first, wrong, end = decode(kernels,2,8)
        self.assertEqual((sum(first.values()),sum(wrong.values()),end),(0,0,0))
        self.assertAlmostEqual(entropy_split(kernels)[2],7)

    def test_witness_gap(self):
        for target in (.2, .3, .5):
            gap = [abs(witness(n,target)[-1]-asymptotic_cost(n,target))
                   for n in (1024, 10**6, 10**9)]
            self.assertLess(gap[-1], gap[0])
            self.assertLess(gap[-1], .15)
