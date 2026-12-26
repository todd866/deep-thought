"""All offsets can vary independently, with phase read before each step."""
from itertools import product, permutations
import unittest


def separates_two_laps(p, w, u, v):
    seen = {}
    for offsets in product(range(2), repeat=2):
        state = 0
        for j, a in enumerate(offsets):
            for t in range(p):
                if seen.setdefault((t,state), j) != j:
                    return False
                state = (v if a <= t < a+w else u)[state]
    return True


def available(p, w, states):
    return sum(separates_two_laps(p,w,u,v) for u,v in
               product(permutations(range(states)), repeat=2))


def read(p, w, m, offsets):
    state = 0
    for j, a in enumerate(offsets):
        for t in range(p):
            yield j, t, state
            if a <= t < a+w:
                state = (state+1) % (w*m)


class Width(unittest.TestCase):
    def test_all_permutation_pairs(self):
        for p in (12, 60):
            self.assertEqual([available(p,1,m) for m in range(1,5)], [0,0,0,0])
            self.assertEqual([available(p,2,m) for m in range(1,5)], [0,0,4,126])
            self.assertTrue(separates_two_laps(p,2,(1,2,0),(0,2,1)))

    def test_independent_offsets(self):
        for h,w,m in product(range(4), range(1,6), range(2,5)):
            p = h+w+1
            seen = {}
            good = True
            for offsets in product(range(h+1), repeat=m):
                for j,t,v in read(p,w,m,offsets):
                    self.assertEqual(v, (j*w+min(w,max(t-offsets[j],0))) % (w*m))
                    good &= seen.setdefault((t,v),j) == j
            self.assertEqual(good,w>h,(h,w,m))

    def test_one_tick(self):
        one = list(read(60,1,2,[0,1]))
        two = list(read(60,2,2,[0,1]))
        self.assertEqual(one[1][1:],one[61][1:])
        self.assertEqual(len(set((t,v) for _,t,v in two)),120)


if __name__ == '__main__':
    unittest.main()
