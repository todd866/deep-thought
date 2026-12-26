"""Follow every pulse offset across a complete cycle, with no boundary reset."""
import unittest
from itertools import permutations, product
from atlas.test_overlap_clock import layer


def loop(u,v,w,p,labels):
    starts = {0}
    seen = {}
    for lap in range(labels):
        states = layer(u,v,w,p,starts)
        for x in set.union(*states[:-1]):
            if seen.setdefault(x,lap) != lap:
                return None
        starts = states[-1]
    return starts,seen


class LapLoop(unittest.TestCase):
    def test_cyclic_decoder(self):
        for w in range(1,17):
            for p in range(2*w-1,4*w+1):
                for labels in (2,3,5,8):
                    d = p if p == 2*w-1 else p-w
                    n = d*labels
                    u = tuple(range(1,n))+(0,)
                    v = u if d == p else tuple(range(n))
                    starts,seen = loop(u,v,w,p,labels)
                    self.assertEqual(starts,{0})
                    self.assertEqual(seen,{x:x//d for x in range(n)})

    def test_no_shorter_even_on_first_cycle(self):
        for w,p,labels in ((1,1,5),(1,3,3),(2,3,2),(2,4,3),(2,5,2)):
            bound = labels*(p if p == 2*w-1 else p-w)
            for n in range(1,bound):
                for u,v in product(permutations(range(n)),repeat=2):
                    self.assertIsNone(loop(u,v,w,p,labels))


if __name__ == '__main__':
    unittest.main()
