from math import log2
import unittest
from atlas.tower_memory import PRIMES, gap, splice, states


class Memory(unittest.TestCase):
    def test_alignment(self):
        def tag(j):
            return ((j & -j).bit_length()-1) % 2
        for k in range(1, 9):
            n = 2**k
            recovered = {}
            for start in range(1, 4*n+1):
                word = tuple(tag(start+i) for i in range(n))
                self.assertEqual(recovered.setdefault(word, start % (n//2)), start % (n//2))

    def test_splice_by_interval_intersection(self):
        for p in PRIMES[:8]:
            a = log2(p) % 1
            for m in (2, 4, 8, 16, 32, 64, 128):
                left = sorted([(j*a)%1 for j in range(m+1)]+[1])
                right = sorted([(-j*a)%1 for j in range(m+1)]+[1])
                g = float(gap(p,m))
                self.assertLessEqual(max(y-x for x,y in zip(left,left[1:])), g+1e-12)
                mass = sum((b-a0)*(d-c) for a0,b in zip(left,left[1:])
                           for c,d in zip(right,right[1:]) if a0 < d and c < b)
                self.assertLessEqual(mass, 2*g+1e-12)

    def test_integer_certificate(self):
        for k, bound in [(8,3490136), (10,34356734054), (12,205177519376562)]:
            p = splice(k)
            self.assertEqual(states(k), bound)
            self.assertLess((bound-1)*p, 1)
            self.assertGreaterEqual(bound*p, 1)
