"""Direct tick checks with the phase provided to the reader."""
import unittest
from math import lcm
from itertools import permutations, product
from atlas.test_overlap_clock import family, layer, good


class RootClock(unittest.TestCase):
    def test_blocks(self):
        for k in range(1,13):
            q = 2*k+1
            w = k*(q+1)
            p = ((2*w-2)//q+1)*q
            u,v = family(q+1)
            first = layer(u,v,w,p,{0})
            second = layer(u,v,w,p,first[-1])
            self.assertEqual(first[-1],{k+1})
            self.assertEqual(first[w],set(range(k+1)))
            self.assertEqual(second[w],set(range(k+1,q+1)))
            self.assertTrue(all(a.isdisjoint(b) for a,b in zip(first[:-1],second[:-1])))

    def test_latest_start_collision(self):
        def step(u,x,n):
            for _ in range(n):
                x = u[x]
            return x

        for size in range(1,6):
            p = 2*lcm(*range(1,size+1))
            for w in range(size*(size-1)//2+1, size*(size-1)//2+4):
                period = p*2*w
                for u,v in product(permutations(range(size)),repeat=2):
                    z = step(u,0,w-1)
                    y = step(v,z,w)
                    start = step(u,y,(period-2*w+1)%p)
                    self.assertTrue(any(step(v,step(u,start,b),w-b)==v[z]
                                        for b in range(w)))

    def test_full_period(self):
        # After the last possible high tick both laps apply the same permutation.
        for k in range(1,51):
            q = 2*k+1
            w = k*(q+1)
            p = lcm(*range(1,2*w))
            self.assertEqual((p-w)%q,k+1)
            self.assertGreaterEqual(p,2*w-1)
        self.assertTrue(good(*family(4),4,420))


if __name__ == '__main__':
    unittest.main()
