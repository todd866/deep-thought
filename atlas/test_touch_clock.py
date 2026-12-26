"""All first histories must be distinguishable from all second histories."""
import unittest
from itertools import permutations, product
from atlas.test_overlap_clock import layer


def decodes(u,v,w,p):
    first = layer(u,v,w,p,{0})
    second = layer(u,v,w,p,first[-1])
    return set.union(*first[:-1]).isdisjoint(set.union(*second[:-1]))


class TouchClock(unittest.TestCase):
    def test_exhaustive(self):
        for w in (1,2):
            p = 2*w-1
            for n in range(1,2*p):
                for u,v in product(permutations(range(n)),repeat=2):
                    self.assertFalse(decodes(u,v,w,p))

    def test_touch_and_one_gap(self):
        for w in range(1,65):
            p = 2*w-1
            cycle = tuple(range(1,2*p))+(0,)
            self.assertTrue(decodes(cycle,cycle,w,p))
            p += 1
            quiet = tuple(range(1,p))+(0,)
            pulse = tuple(range(w))+tuple(range(w+1,p))+(w,)
            self.assertTrue(decodes(quiet,pulse,w,p))


if __name__ == '__main__':
    unittest.main()
