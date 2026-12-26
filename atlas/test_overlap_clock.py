"""Simulate exact trajectories for every offset, including in-burst phases."""
import unittest
from itertools import permutations, product
from math import lcm


def family(w):
    return (tuple(range(1,w-1)) + (0,w-1), tuple(range(1,w)) + (0,))


def layer(u,v,w,p,starts):
    states = [set() for _ in range(p+1)]
    for a,x in product(range(w),starts):
        states[0].add(x)
        for t in range(p):
            x = (v if a <= t < a+w else u)[x]
            states[t+1].add(x)
    return states


def good(u,v,w,p):
    first = layer(u,v,w,p,{0})
    second = layer(u,v,w,p,first[-1])
    return all(a.isdisjoint(b) for a,b in zip(first[:-1],second[:-1]))


class Overlap(unittest.TestCase):
    def test_each_phase(self):
        for w in range(4,65):
            u,v = family(w)
            p = 3*(w-1)
            first = layer(u,v,w,p,{0})
            self.assertEqual(first[-1],{w-2})
            second = layer(u,v,w,p,first[-1])
            self.assertEqual(first[w],{0,1})
            self.assertEqual(second[w],{w-2,w-1})
            self.assertTrue(all(a.isdisjoint(b) for a,b in zip(first[:-1],second[:-1])))

    def test_small_width_boundary(self):
        self.assertFalse(good(*family(3),3,60))
        self.assertTrue(good(*family(4),4,420))
        for size in range(1,4):
            for u,v in product(permutations(range(size)),repeat=2):
                self.assertFalse(good(u,v,4,420))

    def test_commuting_construction(self):
        for w in range(4,7):
            p = lcm(*range(1,2*w))
            self.assertTrue(good(*family(w),w,p))
            self.assertTrue(good(tuple(range(2*w)),tuple(range(1,2*w))+(0,),w,p))


if __name__ == '__main__':
    unittest.main()
